module

public import ComplexGeometry.Topology.Cohomology.Support.SupportedCup
public import ComplexGeometry.Topology.Cohomology.Support.ExtendSupport

/-!
# Computing an absolute cup product near the support of one factor
-/

public section

open CategoryTheory TauCeti Set
open scoped MonoidalCategory

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

namespace ComplexGeometry.Singular.Supported

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {M N L : ModuleCat.{0} ℤ} {p q n : ℕ}
  {S T R : Set X} {A B D : Set Y} {K : Set Z}

variable (μ : M ⊗ N ⟶ L) (hpq : p + q = n)

theorem enlarge_cup (hS : IsClosed S) (hT : IsClosed T) (h : S ∩ T ⊆ R)
    (hRT : R ⊆ T) (a : Supported S M p) (b : Supported T N q) :
    enlarge hRT (cup μ hpq hS hT h a b) =
      cup μ hpq isClosed_univ hT inter_subset_right (enlarge (subset_univ _) a) b := by
  have e := pullback_cup μ hpq hS hT h (ContinuousMap.id X)
    isClosed_univ hT (D := T) inter_subset_right (fun x hx ↦ (hx (mem_univ x)).elim)
    (fun _ hx ↦ hx) (fun _ hx hr ↦ hx (hRT hr)) a b
  change enlarge hRT _ =
    cup μ hpq isClosed_univ hT inter_subset_right (enlarge (subset_univ _) a)
      (enlarge Subset.rfl b) at e
  rwa [enlarge_refl] at e

/-- Compute a cup product near a closed set supporting its second
factor. There the first factor can be replaced by a relative class,
which shrinks the support of the product. -/
theorem forget_eq_cup_of_restrict
    {U : Set X} (hU : IsOpen U) (hT : IsClosed T) (hTU : T ⊆ U)
    (hRT : R ⊆ T) {P : Set U} (hP : IsClosed P)
    (h : P ∩ Subtype.val ⁻¹' T ⊆ Subtype.val ⁻¹' R)
    (a : (TopCat.of X).singularCohomology integerCoefficients.{0} ℤ M p)
    (b : Supported T N q) (v : Supported R L n) (w : Supported P M p)
    (ha : forget w = TopCat.singularCohomologyMap
      (TopCat.ofHom (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, X))) p a)
    (hv : restrict U v = cup μ hpq hP (hT.preimage continuous_subtypeVal) h w (restrict U b)) :
    forget v = (TopCat.of X).singularCup ℤ (ModuleCat.uliftTensorSelfIso ℤ).inv μ p q n hpq
      a (forget b) := by
  obtain ⟨a', rfl⟩ := bijective_forget_univ.2 a
  rw [← forget_cup μ hpq isClosed_univ hT (R := T) inter_subset_right,
    ← forget_enlarge hRT v]
  apply congrArg forget
  apply injective_restrict hU hT hTU
  let f : C(U, X) := ⟨Subtype.val, continuous_subtypeVal⟩
  have hf : MapsTo f univᶜ univᶜ := fun x hx ↦ (hx (mem_univ x)).elim
  have hw : enlarge (subset_univ _) w = pullback f hf a' := by
    apply bijective_forget_univ.1
    rw [forget_enlarge, forget_pullback]
    exact ha
  rw [restrict_enlarge, hv, enlarge_cup μ hpq hP (hT.preimage continuous_subtypeVal) h
    (preimage_mono hRT), hw]
  exact (pullback_cup μ hpq isClosed_univ hT (R := T) inter_subset_right f isClosed_univ
    (hT.preimage continuous_subtypeVal) inter_subset_right hf
    (fun _ hx ↦ hx) (fun _ hx ↦ hx) a' b).symm

end ComplexGeometry.Singular.Supported
