/-
Adapted from ANNS.ChapterIII.HermitianRiemannianMetric and
ANNS.ChapterIII.RiemannianPointFrame by Takayuki Koike, anns-lean
113fc6c5c06e11cce6272a2432dfe3c3284423e9, Apache 2.0, see vendor/LICENSE-ANNS.
Modified for lean-complex-geometry. Use the interleaved Euclidean atlas
and compare its musical map with the actual complex symbol coordinates.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import ComplexGeometryHRR.RealToHolomorphic
public import ANNS.ChapterIII.HermitianRiemannianMetric
public import AtiyahSinger.Geometry.TangentMusical
public import ComplexGeometry.Analysis.Dolbeault.RealAtlas

@[expose] public section

/-! The real index metric associated to the given positive Hermitian form.
The factor two in the real form agrees with the symbol normalization. -/

noncomputable section
namespace IndexInterop

open AtiyahSinger ComplexGeometry ComplexGeometry.DolbeaultRealAtlas
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII ANNS.ChapterIII.OneOne Fundamental.Metric
open Bundle Set Manifold Bornology
open scoped ComplexOrder Manifold ContDiff Bundle Topology

variable {X : Type} [TopologicalSpace X] {n : ℕ} {A : Atlas X} (b : A.Pure n)
  (g : Fundamental.Metric b)

local notation "W" => EuclideanSpace ℝ (Fin (n * 2))
local notation "I" => 𝓘(ℝ, W)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

def interleavedInner (x : X) :
    letI := DolbeaultRealAtlas.charted b
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ := by
  letI := DolbeaultRealAtlas.charted b
  let e := ((tangentSpaceCastModel I x).trans (toComplex n)).symm
  exact e.arrowCongr (e.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)) (realMatrix (g.val x))

theorem interleaved_inner_chart (p y : X) (hy : y ∈ (b.coord p).source) :
    letI := DolbeaultRealAtlas.charted b
    letI := DolbeaultRealAtlas.smooth b 1
    let L := (trivializationAt W (TangentSpace I) p).symmL ℝ y
    ∀ u v : W, interleavedInner b g y (L u) (L v) =
      realMatrix (b.matrixIn g.val (b.coord p) (b.coord p y)) (toComplex n u) (toComplex n v) := by
  let := DolbeaultRealAtlas.charted b
  let := DolbeaultRealAtlas.smooth b 1
  have hx : y ∈ (chartAt W p).source := by
    rw [DolbeaultRealAtlas.chartAt_eq, DolbeaultRealAtlas.source]
    exact hy
  intro L u v
  unfold L
  rw [TangentBundle.symmL_trivializationAt_eq_core hx]
  change OneOne.g (g.val y) (toComplex n (tangentCoordChange I p y y u))
    (toComplex n (tangentCoordChange I p y y v)) = _
  rw [real_velocity_interleaved b p y y hy (b.mem y),
    real_velocity_interleaved b p y y hy (b.mem y)]
  have hc := g.coordinate_inner p y hy (toComplex n u) (toComplex n v)
  let := b.charted
  let := b.real 1
  rw [TangentBundle.symmL_trivializationAt_eq_core hy] at hc
  change OneOne.g (g.val y)
    (tangentCoordChange 𝓘(ℝ, H n) p y y (toComplex n u))
    (tangentCoordChange 𝓘(ℝ, H n) p y y (toComplex n v)) = _ at hc
  rw [b.real_velocity (p := p) (q := y) ⟨hy,b.mem y⟩] at hc
  exact hc

theorem coord_toComplex (p y : X) : toComplex n (coord b p y) = b.coord p y :=
  (toComplex n).apply_symm_apply _

def interleavedChartMatrix (p : X) (w : W) : W →L[ℝ] W →L[ℝ] ℝ :=
  let f := toComplex n
  let K := f.symm.arrowCongr (f.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ))
  K (realMatrix (b.matrixIn g.val (b.coord p) (f w)))

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem smooth_interleavedChartMatrix (p : X) :
    ContDiffAt ℝ ∞ (interleavedChartMatrix b g p) (coord b p p) := by
  let f := toComplex n
  have he : f (coord b p p) = b.coord p p := f.apply_symm_apply _
  have hsm := g.real_smooth (b.admitted p) ((b.coord p).map_source (b.mem p))
  rw [← he] at hsm
  rw [← contDiffWithinAt_univ]
  refine contDiffWithinAt_clm_apply.mpr fun u ↦ contDiffWithinAt_clm_apply.mpr fun v ↦ ?_
  exact (((hsm.comp _ f.contDiff.contDiffAt).clm_apply
    (contDiffAt_const (c := f u))).clm_apply
      (contDiffAt_const (c := f v))).contDiffWithinAt

set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem smooth_interleavedInner :
    letI := DolbeaultRealAtlas.charted b
    letI := DolbeaultRealAtlas.smooth b ∞
    ContMDiff I ((I).prod 𝓘(ℝ, W →L[ℝ] W →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (W →L[ℝ] W →L[ℝ] ℝ) x (interleavedInner b g x)) := by
  let := DolbeaultRealAtlas.charted b
  let := DolbeaultRealAtlas.smooth b ∞
  intro p
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  let f := toComplex n
  let m := interleavedChartMatrix b g p
  have hs : ContMDiffAt I 𝓘(ℝ, W →L[ℝ] W →L[ℝ] ℝ) ∞ m (coord b p p) :=
    contMDiffAt_iff_contDiffAt.mpr (smooth_interleavedChartMatrix b g p)

  have hm : ContMDiffAt I I ∞ (coord b p) p := by
    simpa only [extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp,
      DolbeaultRealAtlas.chartAt_eq] using (contMDiffAt_extChartAt («I» := I) (x := p) (n := ∞))
  apply (hs.comp p hm).congr_of_eventuallyEq
  filter_upwards [(coord b p).open_source.eventually_mem (DolbeaultRealAtlas.mem b p)] with y hy
  have hx : y ∈ (chartAt W p).source := hy
  rw [DolbeaultRealAtlas.source] at hy
  refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ ?_
  rw [inCoordinates_apply_eq₂ hx hx (mem_univ y)]
  simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
    LinearMap.id_apply]
  simp only [← (trivializationAt W (TangentSpace I) p).symmL_apply (R := ℝ) hx]
  rw [interleaved_inner_chart b g p y hy u v]
  change realMatrix (b.matrixIn g.val (b.coord p) (b.coord p y)) (toComplex n u) (toComplex n v) =
    realMatrix (b.matrixIn g.val (b.coord p) (toComplex n (coord b p y))) (toComplex n u) (toComplex n v)
  exact congrArg (fun z ↦ realMatrix (b.matrixIn g.val (b.coord p) z) (toComplex n u) (toComplex n v))
    (coord_toComplex b p y).symm

def interleavedMetric :
    letI := DolbeaultRealAtlas.charted b
    letI := DolbeaultRealAtlas.smooth b ∞
    SmoothTangentMetric (n := n * 2) (M := X) := by
  letI := DolbeaultRealAtlas.charted b
  letI := DolbeaultRealAtlas.smooth b ∞
  let L := fun x : X ↦ (tangentSpaceCastModel I x).trans (toComplex n)
  refine {
    inner := interleavedInner b g
    symm := fun x u v ↦ g_symm (g.property.1 x).isHermitian (L x v) (L x u)
    pos := fun x u hu ↦ g_pos (g.property.1 x) _ ((L x).map_ne_zero_iff.mpr hu)
    isVonNBounded := ?_
    contMDiff := smooth_interleavedInner b g }
  · intro x
    refine ((real_bounded (g.val x) (g.property.1 x)).image
      (L x).symm.toContinuousLinearMap).subset ?_
    exact fun u hu ↦ ⟨L x u, hu, (L x).symm_apply_apply u⟩

end IndexInterop
