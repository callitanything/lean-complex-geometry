module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import ComplexGeometry.Sheaf.Cohomology.Basic
public import ComplexGeometry.Manifold.Germ.ScalarGerm
public import ComplexGeometry.Manifold.Germ.AnalyticChart
public import ComplexGeometry.Sheaf.Function.HolomorphicFunctions
public import ANNS.ChapterIII.OkaManifoldAtlas
public import ANNS.ChapterIII.AtlasDimension
public import ANNS.ChapterIII.PureCharts

/-!
# The structure sheaf in finite complex coordinates
-/

@[expose] public section

open scoped ContDiff Manifold
open ANNS.ChapterIII.ComplexGeometry
noncomputable section

namespace ComplexGeometry.ANNSComparison

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ))

/-- The atlas obtained by identifying the model with a finite product of copies of the complex line. -/
def coordinateAtlas : Atlas M where
  chart x := ⟨n, (chartAt E x).transHomeomorph e.toHomeomorph⟩
  mem x := by simp only [OpenPartialHomeomorph.transHomeomorph_source, mem_chart_source]
  transition x y z hx hy := by
    change z ∈ ((chartAt E x).transHomeomorph e.toHomeomorph).source at hx
    change z ∈ ((chartAt E y).transHomeomorph e.toHomeomorph).source at hy
    rw [OpenPartialHomeomorph.transHomeomorph_source] at hx hy
    refine ⟨continuousAt_id,?_⟩
    have a : AnalyticAt ℂ (chartAt E y ∘ (chartAt E x).symm) (e.symm (e (chartAt E x z))) := by
      rw [e.symm_apply_apply]
      exact ComplexGeometry.analyticAt_change_chart hx hy
    exact (e.analyticAt _).comp <| a.comp (e.symm.analyticAt _)

/-- Every chart of the transferred atlas has the prescribed dimension. -/
theorem pure : (coordinateAtlas E M e).Pure n := fun _ => rfl

/-- The transferred charts have the original domains. -/
theorem inCoord {p x : M} (hp : x ∈ (chartAt E p).source) :
    x ∈ ((ComplexGeometry.ANNSComparison.pure E M e).coord p).source := by
  change x ∈ ((chartAt E p).transHomeomorph e.toHomeomorph).source
  rwa [OpenPartialHomeomorph.transHomeomorph_source]

open ComplexGeometry TopologicalSpace IsManifold

/-- ANNS regularity at a point agrees with complex differentiability of all orders in manifold charts. -/
theorem good_iff (f : M → ℂ) (x : M) :
    (coordinateAtlas E M e).Good f x ↔ ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ f x := by
  rw [← analyticAt_symm_chart_iff x (mem_chart_source E x)]
  change AnalyticAt ℂ ((f ∘ (chartAt E x).symm) ∘ e.symm) (e (chartAt E x x)) ↔ _
  constructor
  · intro h
    have h' := h.comp (e.analyticAt (chartAt E x x))
    simpa only [Function.comp_assoc, e.symm_comp_self, Function.comp_id] using h'
  · intro h
    exact h.comp_of_eq (e.symm.analyticAt _) (e.symm_apply_apply _)

variable (W : Opens M)

/-- Identify the rings on one open set by keeping the values of every function. -/
def functionsEquiv : (coordinateAtlas E M e).Ring W ≃+* HolomorphicFunction E W where
  toFun s := ⟨s.val, by
    intro x
    have h := (good_iff E M e (Atlas.extend s) x.val).mp (Atlas.extend_good s x.property)
    have he : (fun y : W ↦ Atlas.extend s y.val) = s.val := funext (Atlas.extend_eq s)
    rw [← he]
    exact (contMDiffAt_subtype_iff (x := x)).mpr h⟩
  invFun g := (coordinateAtlas E M e).ofGood W (holomorphicGerms.extend g)
    (fun x hx => (good_iff E M e _ x).mpr (holomorphicGerms.contMDiffAt_extend g hx))
  left_inv s := by
    apply Subtype.ext
    exact funext fun x ↦ holomorphicGerms.extend_apply _ x.property
  right_inv g := ContMDiffMap.ext fun x ↦ holomorphicGerms.extend_apply g x.property
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
open CategoryTheory Opposite

/-- The ring equivalences on opens commute with restriction. -/
def structureIso : (coordinateAtlas E M e).scalarSheaf ≅ holomorphicStructureSheaf E M :=
  ObjectProperty.isoMk _ (NatIso.ofComponents
    (fun U ↦ (functionsEquiv E M e U.unop).toRingCatIso) (by intros; rfl))
/-- The sheaf isomorphism preserves each complex scalar. -/
theorem constants (z : ℂ) :
    (structureIso E M e).hom.hom.app (op ⊤) ((coordinateAtlas E M e).object.scalar z) =
       (show (holomorphicStructureSheaf E M).obj.obj (op ⊤) from
         (⟨fun _ ↦ z, contMDiff_const⟩ : HolomorphicFunction E (⊤ : Opens M))) := rfl

variable (N : SheafOfModules.{0} (holomorphicStructureSheaf E M))

/-- Restrict scalars along the isomorphism from the ANNS structure sheaf. -/
abbrev changeBase : SheafOfModules.{0} (coordinateAtlas E M e).scalarSheaf :=
  (SheafOfModules.restrictScalars (structureIso E M e).hom).obj N

/-- Restricting the scalars leaves the underlying additive sheaf unchanged. -/
theorem underlying :
    (SheafOfModules.toSheaf _).obj (changeBase E M e N) =
    ComplexGeometry.additiveSheaf N := rfl

end ComplexGeometry.ANNSComparison
