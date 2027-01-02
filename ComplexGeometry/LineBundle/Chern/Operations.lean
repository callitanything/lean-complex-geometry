module

public import ComplexGeometry.LineBundle.Chern.Basic
public import ANNS.ChapterII.FlatChernNatural
import ComplexGeometry.LineBundle.Continuous.ContinuousRefinement
import ComplexGeometry.LineBundle.Tensor.Iso

/-!
# Tensor products and naturality of the first Chern class
-/

@[expose] public noncomputable section

open Function Set TopologicalSpace ANNS.CousinData
open ANNS.AlgebraicTopology ANNS.ChapterII.ContinuousAtlas
open scoped Topology ContDiff Manifold

namespace ComplexGeometry

namespace LineCocycle

variable {E ι κ : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [ParacompactSpace M]
  (L : LineCocycle E M ι) (K : LineCocycle E M κ)

omit [T2Space M] [ParacompactSpace M] in
private theorem tensorGauge (A : LineCocycle E M M) (B : LineCocycle E M M) :
    GaugeRelated (A.tensor B).continuousCocycle
      (tensorData (X := TopCat.of M) A.continuousCocycle B.continuousCocycle) := by
  let c := (A.tensor B).continuousCocycle
  let D : Change c (tensorData (X := TopCat.of M) A.continuousCocycle B.continuousCocycle)
      (M × M) := ⟨c.U,c.isOpen_U,c.cover,id,id,fun _ ↦ Subset.rfl,
    fun _ ↦ Subset.rfl,fun _ _ ↦ 1,fun _ ↦ continuousOn_const⟩
  apply gauge_of_change D
  intro i j x hi hj
  change 1 * c.transition i j x * (1 : ℂˣ)⁻¹ =
    A.continuousCocycle.transition i.1 j.1 x * B.continuousCocycle.transition i.2 j.2 x
  rw [one_mul,inv_one,mul_one]
  change x ∈ (A.tensor B).domain i at hi
  change x ∈ (A.tensor B).domain j at hj
  apply Units.ext
  exact ((A.tensor B).continuousCocycle_val hi hj).trans (by
    rw [Units.val_mul,A.continuousCocycle_val hi.1 hj.1,B.continuousCocycle_val hi.2 hj.2]
    rfl)

/-- The first Chern class of a tensor product is the sum of the classes. -/
theorem firstChern_tensor :
    (L.tensor K).firstChern = L.firstChern + K.firstChern := by
  rw [← (L.centeredIso.tensor K.centeredIso).firstChern_eq,firstChern_eq_singularChern]
  let P := (Datum.mk M L.centered.continuousCocycle).bundle ℂ
  let Q := (Datum.mk M K.centered.continuousCocycle).bundle ℂ
  refine Eq.trans ?_ (singularChern_tensor (X := TopCat.of M) P Q)
  unfold singularChern
  exact congrArg _ ((chern_eq_iff_gauge (X := TopCat.of M) _ _).mpr
    (tensorGauge L.centered K.centered))

theorem firstChern_trivial (E : Type*) (M : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [ParacompactSpace M] :
    (trivial E M).firstChern = 0 := by
  have h := (trivial E M).tensorTrivial.firstChern_eq
  rw [firstChern_tensor,add_eq_left] at h
  exact h

/-- The first Chern class vanishes exactly for continuously trivial lines. -/
theorem firstChern_eq_zero_iff :
    L.firstChern = 0 ↔ L.IsContinuouslyTrivial := by
  rw [← firstChern_trivial E M,eq_comm,firstChern_eq_iff_gauge,isContinuouslyTrivial_iff_gauge]

variable {F : Type*} {N : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace N] [ChartedSpace F N] [T2Space N] [ParacompactSpace N]
  {f : N → M}
  (hf : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ f)

/-- The first Chern class commutes with pullback. -/
theorem firstChern_pullback :
    (L.pullback hf).firstChern = singularPullback ℤ (⟨f,hf.continuous⟩ : C(N,M)) 2 L.firstChern := by
  rw [← (L.centeredIso.pullback hf).firstChern_eq,firstChern_eq_singularChern,
    continuousCocycle_pullback]
  exact singularChern_pull (X := TopCat.of M) (Y := TopCat.of N)
    (TopCat.ofHom (⟨f,hf.continuous⟩ : C(N,M))) L.centered.continuousCocycle

end LineCocycle

end ComplexGeometry
