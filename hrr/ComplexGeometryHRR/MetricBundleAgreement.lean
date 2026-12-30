module

public import ComplexGeometryHRR.MetricPointOverlap

@[expose] public section

/-! Equality of the continuous and pointwise comparisons, and independence
of the selected display on overlaps. -/
noncomputable section
namespace IndexInterop
open AtiyahSinger AtiyahSinger.ComplexBundle Bundle
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry.HolBundle ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation
open HolBundle.Presentation.Hodge.DisplayProbe ComplexGeometry.DolCoordinates
open ComplexGeometry.DolParityCoordinates ComplexGeometry.DolbeaultSymbol
open scoped Bundle Manifold TensorProduct
attribute [local instance] holTangentNorm holTangentNormedSpace
  exteriorAlgebraNormedAddCommGroup exteriorAlgebraNormedSpace exteriorTopology
  exteriorParityTopology isFiniteRank_exteriorParity isFiniteRank_pullback tensorTopology

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {A : Atlas X}
  {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (Bundle.TotalSpace (H r) V)] {P : HolBundle.Presentation A V r}
  (b : A.Pure n) (g : Fundamental.Metric b)
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] (δ : ZMod 2)
  (e : F ≃L[ℂ] ComplexGeometry.DolParityCoordinates.Model n r δ.val)
local notation "HT" => (TangentSpace 𝓘(ℂ, H n) : X → Type)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem displayBundleIso_eq_point (i : X) :
    letI := b.charted
    letI := b.complex 1
    letI := modelTopology (H n) HT
    letI := modelTopology (H r) V
    let D := (productCore b P 0 (degree δ.val) e).Fiber
    letI := modelTopology F D
    ∀ x : (fixedDisplay b P i).base,
      (displayBundleIso (P := P) b δ e g i).linearEquiv x = displayPointIso b g δ e i x.val x.property := by
  let := b.charted
  let := b.complex 1
  let := modelTopology (H n) HT
  let := modelTopology (H r) V
  let D := (productCore b P 0 (degree δ.val) e).Fiber
  let := modelTopology F D
  dsimp only
  intro x
  apply LinearEquiv.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul a v =>
    apply (((productCore b P 0 (degree δ.val) e).localTriv i).linearEquivAt ℂ x.val x.property).injective
    apply e.injective
    apply (parityCoordinates (ZMod.val_lt δ)).injective
    apply Subtype.ext
    exact (displayBundleIso_pure (P := P) b g δ e i x a v).trans
      (displayPointIso_pure b g δ e i x.val x.property a v).symm
  | add z w hz hw => simp only [map_add, hz, hw]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
omit [FiniteDimensional ℂ F] in
theorem displayPointIso_overlap (i j x : X)
    (hi : x ∈ (fixedDisplay b P i).base) (hj : x ∈ (fixedDisplay b P j).base) :
    letI := b.charted
    letI := b.complex 1
    displayPointIso b g δ e i x hi = displayPointIso b g δ e j x hj := by
  let := b.charted
  let := b.complex 1
  apply LinearEquiv.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul a v => exact displayPointIso_overlap_pure b g δ e i j x hi hj a v
  | add z w hz hw => simp only [map_add, hz, hw]
