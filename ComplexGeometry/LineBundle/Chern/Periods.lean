module

public import ComplexGeometry.LineBundle.Chern.Basic
import ComplexGeometry.LineBundle.Continuous.FlatPullback
public import ANNS.ChapterII.FlatChernTorsion
import ComplexGeometry.Topology.Betti.BettiCharacter
public import ComplexGeometry.LineBundle.Continuous.FlatFrame
public import ComplexGeometry.Topology.Betti.Basic
import ComplexGeometry.Manifold.Chart.ManifoldContractibleBasis

/-!
# Chern periods and continuous flatness

The character on integral two-cycles sees the free part of the
Chern class. Vanishing periods suffice for continuous flatness,
without a finite-generation assumption on homology.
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

/-- Evaluation of the integral Chern class on integral homology. -/
def chernPeriods : IntegralHomology M 2 →ₗ[ℤ] ℤ :=
  evalSingular M ℤ 2 L.firstChern

omit [T2Space M] [ParacompactSpace M] in
private theorem flatPresentation_iff :
    L.AdmitsFlatPresentation ↔ ∃ F : Flat.Presented M ℂˣ ℂ,
      ((Datum.mk M L.centered.continuousCocycle).bundle ℂ).atlas.Isomorphic F.space.atlas := by
  have a := L.centeredIso.gaugeRelated
  constructor
  · rintro ⟨J,c,hc,he⟩
    exact ⟨⟨(Datum.mk J c).bundle ℂ,hc⟩,(Atlas.isomorphic_iff _ _).mpr (a.trans he)⟩
  · rintro ⟨F,he⟩
    exact ⟨F.space.Index,F.space.atlas.cocycle,F.flat,
      a.symm.trans ((Atlas.isomorphic_iff _ _).mp he)⟩

theorem admitsFlatPresentation_iff_chernPeriods :
    L.AdmitsFlatPresentation ↔ L.chernPeriods = 0 :=
  L.flatPresentation_iff.trans (admits_flat_iff_periods (X := TopCat.of M)
    (locallyContractible_of_real_model E M) ((Datum.mk M L.centered.continuousCocycle).bundle ℂ))

theorem admitsFlatPresentation_iff_torsion [Module.Finite ℤ (FirstHomology M)] :
    L.AdmitsFlatPresentation ↔ L.firstChern ∈ Submodule.torsion ℤ (SingularCohomology M ℤ 2) :=
  L.flatPresentation_iff.trans (flat_iff_torsion (X := TopCat.of M)
    (locallyContractible_of_real_model E M) ((Datum.mk M L.centered.continuousCocycle).bundle ℂ))

theorem chernPeriods_eq_zero_of_bettiNumber_eq_zero (hb : bettiNumber M 2 = 0) :
    L.chernPeriods = 0 := by
  have h := (bettiNumber_eq_zero_iff_no_character 2).mp hb
    ((Int.castRingHom ℝ).toAddMonoidHom.comp L.chernPeriods.toAddMonoidHom)
  ext x
  have he : (L.chernPeriods x : ℝ) = 0 := DFunLike.congr_fun h x
  exact_mod_cast he

theorem admitsFlatPresentation_of_bettiNumber_eq_zero (hb : bettiNumber M 2 = 0) :
    L.AdmitsFlatPresentation :=
  L.admitsFlatPresentation_iff_chernPeriods.mpr (L.chernPeriods_eq_zero_of_bettiNumber_eq_zero hb)

variable {F : Type*} {N : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace N] [ChartedSpace F N]
  {f : N → M}
  (hf : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ f)

theorem isContinuouslyTrivial_pullback_of_bettiNumber_eq_zero [SimplyConnectedSpace N]
    (hb : bettiNumber M 2 = 0) : (L.pullback hf).IsContinuouslyTrivial :=
  (L.admitsFlatPresentation_of_bettiNumber_eq_zero hb).isContinuouslyTrivial_pullback hf

end LineCocycle

end ComplexGeometry
