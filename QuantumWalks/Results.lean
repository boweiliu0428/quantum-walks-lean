module

public import QuantumWalks.Transfer
public import QuantumWalks.Size
public import QuantumWalks.Average
public import QuantumWalks.Connected
public import QuantumWalks.Spectrum

@[expose] public section

/-! The two questions are numbered as in the journal version of Coutinho and Guo (2024). -/

namespace QuantumWalks
open Filter MeasureTheory Matrix
open scoped Topology

/-- Perfect transfer of the ordinary adjacency walk, including a positive
time and a common phase of unit modulus. -/
def PerfectTransfer {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (a b : V) : Prop :=
  ∃ t : ℝ, 0<t ∧ ∃ γ : ℂ, ‖γ‖=1 ∧
    (NormedSpace.exp ((-(t:ℂ)*Complex.I) • G.adjMatrix ℂ)).col a = γ • Pi.single b 1

/-- Entrywise Cesàro mean of the transition probabilities of the adjacency walk. -/
def IsAverageMixing {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (M : Matrix V V ℝ) : Prop :=
  ∀ x v, Tendsto (fun T : ℝ => (∫ t in 0..T, Complex.normSq
      (NormedSpace.exp ((-(t:ℂ)*Complex.I) • G.adjMatrix ℂ) x v))/T)
    atTop (𝓝 (M x v))

open Transfer in
/-- For every distance d ≥ 2, the explicit graph is connected and bipartite,
has polynomially many edges and vertices, and transfers perfectly across its diameter. -/
theorem problem22 (d : ℕ) (hd : 2≤d) :
    (network d).Connected ∧ (network d).IsBipartite ∧
    (network d).diam=d ∧ Fintype.card (Vertex d) ≤ 1600*d^4 ∧
    (network d).edgeFinset.card ≤ 8000*d^6 ∧
    ∃ a b : Vertex d, (network d).dist a b=d ∧ PerfectTransfer (network d) a b := by
  have hv : Fintype.card (Vertex d) ≤ 1600*d^4 := calc
    _ ≤ (d+1)*(4*(d+1))*(10*d)^2 := vertex_bound d (by omega)
    _ ≤ (2*d)*(4*(2*d))*(10*d)^2 := by gcongr <;> omega
    _ = _ := by ring
  have he := edge_bound hd
  have hscale := (scale_bounds (by omega : 0<d)).2
  have hb := Nat.mul_le_mul hv (Nat.mul_le_mul_right d hscale.le)
  have hi : 1600*d^4*(10*d*d) = 2*(8000*d^6) := by ring
  rw [hi] at hb
  refine ⟨network_connected hd,bipartite d,diameter hd,hv,by omega,
    (source d hd).vertex,(sink d hd).vertex,terminal_distance hd,?_⟩
  have hs : 0 < scale d := Nat.two_pow_pos _
  refine ⟨Real.pi/(2*scale d),by positivity,(-Complex.I)^d,by simp,?_⟩
  have hz : (-(↑(Real.pi/(2*(scale d:ℝ))):ℂ)*Complex.I) = -(Real.pi:ℂ)*Complex.I/(2*scale d) := by
    push_cast; ring
  rw [hz]
  exact perfect_transfer hd

open Mixing in
/-- The graph of order 4^j has time-average mixing rank exactly two.
Distinct orders give infinitely many isomorphism classes. -/
theorem problem41 (j : ℕ) (hj : 3≤j) :
    let n := j-3
    (graph n).Connected ∧ Fintype.card (Vert n)=4^j ∧
      ∃ M : Matrix (Vert n) (Vert n) ℝ, IsAverageMixing (graph n) M ∧ M.rank=2 := by
  let n := j-3
  refine ⟨connected n,?_,mixing n,?_,mixing_rank n⟩
  · rw [graph_order]; congr 1; omega
  · intro x v
    have H := (Complex.continuous_re.tendsto _).comp (average_limit n x v)
    simpa only [walk,Function.comp_def,intervalIntegral.integral_ofReal,
      ← Complex.ofReal_div,Complex.ofReal_re] using H

end QuantumWalks
