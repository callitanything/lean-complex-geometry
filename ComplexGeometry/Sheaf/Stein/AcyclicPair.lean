module

import ComplexGeometry.Sheaf.Stein.CousinRestriction
import ComplexGeometry.Sheaf.DirectImage.Vanishing.FiberExactness
public import ComplexGeometry.Sheaf.Coherent.Grauert
public import ComplexGeometry.Sheaf.Open.Restriction.ResolutionRestriction

/-!
# Fiber neighborhoods covered by two acyclic opens
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits Opposite
open Oka Oka.AnalyticSheaf Oka.Grauert Oka.Transfer Oka.Grauert.Resolution

variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
  {A : SheafOfModules.{0} R} (J : InjectiveResolution A)
  {U V W P Q : Opens X} {n : ℕ}

/-- Two opens covering a set even after the shrink needed to solve the
additive Cousin problem on their intersection. -/
def HasAcyclicPair (A : SheafOfModules.{0} R) (S : Set X) (W : Opens X) : Prop :=
  ∃ U V P Q : Opens X, U ⊔ V ≤ W ∧ Acyclic A U ∧ Acyclic A V ∧ Acyclic A (U ⊓ V) ∧
    S ⊆ ↑(P ⊔ Q : Opens X) ∧ ∃ (i : P ≤ U) (j : Q ≤ V), SplitsOnSmallerPair A i j

variable {S : Set X}

theorem hasAcyclicPair_of_acyclic (h : Acyclic A U) (hu : S ⊆ U) (i : U ≤ W) :
    HasAcyclicPair A S W := by
  refine ⟨U,U,U,U,sup_le i i,h,h,by rwa [inf_idem],by rwa [sup_idem],le_rfl,le_rfl,?_⟩
  intro s
  refine ⟨rst _ (le_inf le_rfl le_rfl) s,0,?_⟩
  rw [rst_zero,sub_zero,rst_rst]

theorem HasAcyclicPair.exactAfter (h : HasAcyclicPair A S W) (n : ℕ) :
    ∃ (D : Opens X) (i : D ≤ W), S ⊆ D ∧ ExactAfter J i n := by
  obtain ⟨U,V,P,Q,k,hU,hV,hI,hS,i,j,hc⟩ := h
  have hu := exactOn J n (hU (n+1) (Nat.succ_pos _))
  have hv := exactOn J n (hV (n+1) (Nat.succ_pos _))
  refine ⟨P ⊔ Q,(sup_le_sup i j).trans k,hS,?_⟩
  cases n with
  | zero => exact (exactAfter_zero_of_splits J i j hu hv hc).mono le_rfl k
  | succ r =>
    have hi := exactOn J r (hI (r+1) (Nat.succ_pos _))
    exact (exactAfter_refl (exact_union J hu hv hi)).mono (sup_le_sup i j) k

section

variable {E F : Type*} {M N : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace N] [ChartedSpace F N]
  {p : M → N} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p)
  {L : SheafOfModules.{0} (holomorphicStructureSheaf E M)}

theorem isZero_higherDirectImage_of_acyclicPair (hclosed : IsClosedMap p)
    (h : ∀ (z : N) (U : Opens M), p ⁻¹' {z} ⊆ U → HasAcyclicPair L (p ⁻¹' {z}) U)
    (n : ℕ) : IsZero (higherDirectImage hp L (n+1)) :=
  isZero_higherDirectImage_of_exactAfter hp (injectiveResolution L) hclosed n
    (fun z U hu ↦ (h z U hu).exactAfter _ n)

end

end ComplexGeometry
