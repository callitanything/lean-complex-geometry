module

import ComplexGeometry.Topology.Cohomology.Support.SupportedTop
import ComplexGeometry.Topology.Cohomology.Support.LocalizeCup
public import ComplexGeometry.Topology.Cohomology.Support.ExtendSupport
public import ComplexGeometry.Topology.Cohomology.Support.SupportedCup
public import ComplexGeometry.Topology.Cohomology.Support.SupportedPoint
public import TauCeti.AlgebraicTopology.Cohomology.FundamentalClass

/-!
# Evaluation of a product localized at one point
-/

public section

open CategoryTheory TauCeti Set Module
open scoped MonoidalCategory

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

namespace ComplexGeometry.Singular.Supported

variable {X : Type} [TopologicalSpace X] {M N L : ModuleCat.{0} ℤ}
  {p q n : ℕ} {S T R D U : Set X} {x : X}

theorem nearPoint_eq_enlarge (hx : x ∈ U) (v : Supported {x} L n) :
    nearPoint hx v =
      enlarge (show Subtype.val ⁻¹' {x} ⊆ ({⟨x,hx⟩} : Set U) from fun _ h ↦ Subtype.ext h)
        (restrict U v) := by
  unfold nearPoint enlarge restrict
  erw [← pullback_comp]
  rfl

variable (μ : M ⊗ N ⟶ L) (hpq : p + q = n)

theorem enlarge_cup_target (hS : IsClosed S) (hT : IsClosed T)
    (h : S ∩ T ⊆ R) (hRD : R ⊆ D)
    (a : Supported S M p) (b : Supported T N q) :
    enlarge hRD (cup μ hpq hS hT h a b) = cup μ hpq hS hT (h.trans hRD) a b := by
  have e := pullback_cup μ hpq hS hT h (ContinuousMap.id X)
    hS hT (h.trans hRD) (fun _ hx ↦ hx) (fun _ hx ↦ hx) (fun _ hx hr ↦ hx (hRD hr)) a b
  change enlarge hRD _ =
    cup μ hpq hS hT (h.trans hRD) (enlarge Subset.rfl a) (enlarge Subset.rfl b) at e
  rwa [enlarge_refl, enlarge_refl] at e

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E X] [T2Space X] [CompactSpace X]

/-- Only the restriction of the first factor to a neighborhood of the support
of the second is needed. If represented with support meeting that of the second
in one point, the pairing can be computed on a single local orientation. -/
theorem eval_cup_at_point (o : HomologicalOrientation X E n)
    (hd : finrank ℝ E = n) (hU : IsOpen U) (hT : IsClosed T) (hTU : T ⊆ U)
    (hx : x ∈ T) {P : Set U} (hP : IsClosed P)
    (h : P ∩ Subtype.val ⁻¹' T ⊆ ({⟨x,hTU hx⟩} : Set U))
    (a : (TopCat.of X).singularCohomology integerCoefficients.{0} ℤ M p)
    (b : Supported T N q) (w : Supported P M p)
    (ha : forget w = TopCat.singularCohomologyMap
      (TopCat.ofHom (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, X))) p a) :
    o.evalFundamentalClass hd L (ContinuousMap.id X)
      ((TopCat.of X).singularCup ℤ (ModuleCat.uliftTensorSelfIso ℤ).inv μ p q n hpq a (forget b)) =
    localEval ((hU.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨x,hTU hx⟩ n).symm (o x))
      (cup μ hpq hP (hT.preimage continuous_subtypeVal) h w (restrict U b)) := by
  have h' : P ∩ Subtype.val ⁻¹' T ⊆ Subtype.val ⁻¹' {x} :=
    fun _ ht ↦ congrArg Subtype.val (mem_singleton_iff.mp (h ht))
  obtain ⟨v, hv⟩ := surjective_restrict hU isClosed_singleton (singleton_subset_iff.mpr (hTU hx))
    (cup μ hpq hP (hT.preimage continuous_subtypeVal) h' w (restrict U b))
  rw [← forget_eq_cup_of_restrict μ hpq hU hT hTU (singleton_subset_iff.mpr hx)
    hP h' a b v w ha hv, eval_forget, ← localEval_nearPoint hU (hTU hx) (o x) v,
    nearPoint_eq_enlarge, hv, enlarge_cup_target]

end ComplexGeometry.Singular.Supported
