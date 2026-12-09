module

public import QuantumWalks.Mixing
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

@[expose] public section

namespace QuantumWalks.Mixing

private theorem seed_paths : ∀ x : Fin 32, x=0 ∨ (graph 0).Adj (false,(0:Fin 32)) (false,x) ∨
    ∃ y : Fin 32, (graph 0).Adj (false,(0:Fin 32)) (false,y) ∧ (graph 0).Adj (false,y) (false,x) := by
  simp only [graph]
  decide +kernel

private def includeOld (n : ℕ) : graph n →g graph (n+1) where
  toFun v := (v.1,v.2,false,false)
  map_rel' := fun h => h

private theorem selector_origin (n : ℕ) (r : Bool) : selector n r (origin n)=1 := by
  have h : quadraticSign n (origin n)=false ∧ zBit n (origin n)=false := by
    induction n with
    | zero => decide
    | succ n ih => simp [origin,quadraticSign,zBit,ih]
  simp [selector,phase,h,sign]

theorem reachable_first (n : ℕ) (x : Frequency n) :
    (graph n).Reachable (false,origin n) (false,x) := by
  induction n with
  | zero =>
    rcases seed_paths x with h|h|⟨y,hy,hx⟩
    · subst x; exact .refl _
    · exact h.reachable
    · exact hy.reachable.trans hx.reachable
  | succ n ih =>
    rcases x with ⟨x,e,f⟩
    have h : (graph (n+1)).Reachable (false,origin (n+1)) (false,x,false,false) :=
      (ih x).map (includeOld n)
    have hu (b : Bool) : (graph (n+1)).Adj (false,x,false,b) (false,x,true,b) := by
      change connection (n+1) .first (plus n x x,true,xor b b)=1
      simp [plus_self,connection,selector_origin]
    have hv (a : Bool) : (graph (n+1)).Adj (false,x,a,false) (false,x,a,true) := by
      change connection (n+1) .first (plus n x x,xor a a,true)=1
      simp [plus_self,connection,selector_origin]
    cases e <;> cases f
    · exact h
    · exact h.trans (hv false).reachable
    · exact h.trans (hu false).reachable
    · exact (h.trans (hu false).reachable).trans (hv true).reachable

theorem connected (n : ℕ) : (graph n).Connected := by
  have h (v : Vert n) : (graph n).Reachable (false,origin n) v := by
    rcases v with ⟨b,x⟩
    cases b
    · exact reachable_first n x
    · apply (reachable_first n x).trans
      apply SimpleGraph.Adj.reachable
      change connection n .cross (plus n x x)=1
      rw [plus_self]; exact (origin_values n).2.2
  exact ⟨fun a b => (h a).symm.trans (h b)⟩

end QuantumWalks.Mixing
