module

public import ComplexGeometry.Surface.Inoue.Upper.Period.RegularValues
public import ComplexGeometry.Fibration.Curve.CurveFibrePaths
public import ComplexGeometry.Topology.Betti.VerticalCharacter

/-!
# The log-height character is independent of characters from the base
-/

public section

open Function Set TopologicalSpace
open scoped Manifold ContDiff

namespace ComplexGeometry.IsLocallyUpperFamily

theorem isPathConnected_fibre {B X E I : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
    [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace I] [ChartedSpace I X] {J : ModelWithCorners ℂ E I} {π : C(X,B)}
    (h : IsLocallyUpperFamily J π) (b : B) : IsPathConnected (π ⁻¹' {b}) := by
  obtain ⟨P,hb⟩ := h b
  let k : InouePlane → X := fun z ↦ P.p (z,⟨b,hb⟩)
  have hk : Continuous k := P.chart.contMDiff.continuous.comp
    (continuous_id.prodMk continuous_const)
  have he : range k = π ⁻¹' {b} := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      exact P.over (z,⟨b,hb⟩)
    intro hx
    change π x = b at hx
    obtain ⟨⟨z,t⟩, rfl⟩ := P.onto x (hx.symm ▸ hb)
    have heq : t = ⟨b,hb⟩ := Subtype.ext ((P.over (z,t)).symm.trans hx)
    exact ⟨z,by rw [heq]⟩
  rw [← he]
  exact isPathConnected_range hk

universe u

variable {E F : Type*} {X B : Type u}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  (e : E ≃ₗ[ℂ] F × ℂ) {f : X → B}
  (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ f) (hpr : IsProperMap f)
  (h : IsLocallyUpperFamily 𝓘(ℂ, E)
    (⟨tubeProjection hf.continuous (regularValueOpen e hf hpr), continuous_tubeProjection _ _⟩ :
      C(fibreTube hf.continuous (regularValueOpen e hf hpr), regularValueOpen e hf hpr)))

include h

theorem isPathConnected_regular_fibre (b : B) (hb : b ∈ regularValueOpen e hf hpr) :
    IsPathConnected (f ⁻¹' {b}) := by
  let V := regularValueOpen e hf hpr
  let U := fibreTube hf.continuous V
  let π := tubeProjection hf.continuous V
  have he : Subtype.val '' (π ⁻¹' {⟨b,hb⟩}) = f ⁻¹' {b} := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact congrArg Subtype.val (show π y = ⟨b,hb⟩ from hy)
    intro hx
    change f x = b at hx
    exact ⟨⟨x, show f x ∈ V from hx.symm ▸ hb⟩, Subtype.ext hx, rfl⟩
  rw [← he]
  exact (h.isPathConnected_fibre ⟨b,hb⟩).image (continuous_subtypeVal (p := fun x ↦ x ∈ U))

theorem surjective_of_regular : Surjective f := by
  have hd : Dense (range f) := by
    apply (dense_regularValueOpen_curve hf e hpr).mono
    intro b hb
    exact (h.isPathConnected_regular_fibre e hf hpr b hb).nonempty
  exact range_eq_univ.mp ((hpr.isClosedMap.isClosed_range.closure_eq).symm.trans hd.closure_eq)

variable [ConnectedSpace X] [T2Space B] [Nontrivial B]

theorem isPathConnected_all_fibres [T2Space X] (b : B) : IsPathConnected (f ⁻¹' {b}) :=
  isPathConnected_fibre_curve hf (h.surjective_of_regular e hf hpr) (fun y hy ↦
    (h.isPathConnected_regular_fibre e hf hpr y hy).isConnected.isPreconnected) hpr b

/-- A fibre period supplies an extra character, even with singular
fibres and with no finite generation hypothesis on homology. -/
theorem firstBettiNumber_add_one_le_of_regular :
    firstBettiNumber B + 1 ≤ firstBettiNumber X := by
  have hs := surjective_firstHomology_map_curve_of_isClosedMap hf (h.surjective_of_regular e hf hpr)
    (fun y hy ↦ (h.isPathConnected_regular_fibre e hf hpr y hy).isConnected.isPreconnected)
    hpr.isClosedMap
  obtain ⟨L,_,_,hL⟩ := h.exists_positive_period_of_regular e hf hpr
  obtain ⟨b,hb⟩ := (dense_regularValueOpen_curve hf e hpr).nonempty
  obtain ⟨a,ha⟩ := hL b hb
  exact firstBettiNumber_add_one_le_of_character hs
    (FirstHomology.map_fibre (⟨f,hf.continuous⟩ : C(X,B)) (b := b) a) ha.ne'

end ComplexGeometry.IsLocallyUpperFamily
