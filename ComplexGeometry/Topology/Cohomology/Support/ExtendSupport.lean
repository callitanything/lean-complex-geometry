module

public import ComplexGeometry.Topology.Cohomology.Support.Basic

/-!
# Enlarging supports
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti Set

namespace ComplexGeometry.Singular.Supported

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {M N L : ModuleCat.{0} ℤ} {p q n : ℕ}
  {S T R : Set X} {A B D : Set Y} {K : Set Z}

def enlarge (h : S ⊆ T) (a : Supported S M n) : Supported T M n :=
  pullback (ContinuousMap.id X) (fun _ hx hs ↦ hx (h hs)) a

theorem forget_enlarge (h : S ⊆ T) (a : Supported S M n) :
    forget (enlarge h a) = forget a := by
  erw [enlarge, forget_pullback, show TopCat.ofHom (ContinuousMap.id X) = 𝟙 _ from rfl,
    TopCat.singularCohomologyMap_id, ConcreteCategory.id_apply]

@[simp] theorem enlarge_refl (a : Supported S M n) : enlarge Subset.rfl a = a := by
  unfold enlarge pullback
  erw [TopPair.ofSubsetMap_id, TopPair.singularCohomologyMap_id, ConcreteCategory.id_apply]

theorem restrict_enlarge (U : Set X) (h : S ⊆ T) (a : Supported S M n) :
    restrict U (enlarge h a) =
      enlarge (preimage_mono (f := (Subtype.val : U → X)) h) (restrict U a) := by
  unfold enlarge restrict
  erw [← pullback_comp, ← pullback_comp]
  rfl

theorem enlarge_univ_eq_iff {a : Supported S M n} {b : Supported T M n} :
    enlarge (subset_univ _) a = enlarge (subset_univ _) b ↔ forget a = forget b := by
  rw [← bijective_forget_univ.1.eq_iff, forget_enlarge, forget_enlarge]

end ComplexGeometry.Singular.Supported
