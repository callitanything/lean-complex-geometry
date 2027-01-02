module

import ComplexGeometry.Surface.Fibration.DirectImage.TubeFirstFrame
import ComplexGeometry.Surface.Elliptic.Residue.LocalHorizontalResidue
import ComplexGeometry.Surface.Residue.Evaluation.EvaluationTraceSurjection
import ComplexGeometry.Manifold.Chart.SimplyConnectedChart
public import ComplexGeometry.AnalyticSet.Hypersurface.Basic
public import ComplexGeometry.Fibration.DirectImage.App
public import ComplexGeometry.Surface.Elliptic.Fibers
public import ComplexGeometry.Surface.Residue.Horizontal.HorizontalTrace
public import ComplexGeometry.Topology.FiberBundle.Restriction.TubeProper
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.PicardGroup
import ComplexGeometry.Fibration.Connected.SingleRegularFiber

/-!
# Local comparison for a genus one fibration at an arbitrary value
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Oka.Grauert.Locality

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [T2Space X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [PreconnectedSpace X] (hpr : IsProperMap p)
  [PreconnectedSpace B] (e : E ≃ₗ[ℂ] ℂ × ℂ) (c : B)
  (hd : ∀ x, p x = c → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  (hc : IsConnected (p ⁻¹' {c}))
  (hg : (regularFiberAtlas e hp c hd).genus = 1)

open LineCocycle HolomorphicModule

include hpr hc hg

variable [Nontrivial B] (b : B) {Z : Set X} (hz : IsClosed Z) (hf : (Z ∩ p ⁻¹' {b}).Finite)
  {ι : Type*} {A : LineCocycle ℂ B ι}
  (φ : A.moduleSheaf ≅ (holomorphicPushforward hp).obj (canonicalLine E X).moduleSheaf)

include hz hf in
/-- Around each point one curve works for every frame of the canonical
direct image. The open of factorization can depend on the frame. -/
theorem exists_elliptic_local_residue :
    ∃ x ∈ hypersurfaceRegularLocus E (p ⁻¹' {b}), x ∉ Z ∧
      ∃ V : Opens B, b ∈ V ∧ IsConnected (V : Set B) ∧ V ≤ A.domain (A.indexAt b) ∧
      ∀ (U : Opens B) (hb : b ∈ U), IsConnected (U : Set B) → U ≤ V →
        ∃ (D : Set (fiberTube hp.continuous U))
          (hD : IsSmoothHorizontalCurve E (tubeProjection hp.continuous U) D),
          D ⊆ Subtype.val ⁻¹' Zᶜ ∧ x ∈ Subtype.val '' D ∧
          ∀ s : A.sectionsOn U, (∀ y, s.val y ≠ 0) →
          let f := contMDiff_tubeProjection hp U
          let g := isProperMap_tubeProjection hp.continuous hpr U
          let T := fiberTube hp.continuous U
          let ηU := canonicalOpenEquiv E T (directApp hp φ.hom U s)
          ∃ W : Opens U, (⟨b,hb⟩ : U) ∈ W ∧ Epi ((resF W _).map (hD.boundary f)) ∧
            ∃! ψ : Oka.Stein.Open.restrict W (holomorphicFirstDirectImage f) ≅
                Oka.Stein.Open.restrict W (canonicalLine ℂ U).moduleSheaf,
              (resF W _).map (hD.boundary f) ≫ ψ.hom = (resF W _).map (hD.trace f e g ηU) := by
  obtain ⟨y,hy⟩ := exists_ne b
  obtain ⟨u,hu⟩ := surjective_of_nonempty_regularFiber hp hpr hd hc.nonempty y
  have ht := dense_fiberDivisorSection hp b ⟨u,hu.trans_ne hy⟩
  obtain ⟨x,hx,hz',V,hb,hV,h⟩ := exists_evaluation_trace_surjections hp ht hpr e hz hf φ
  obtain ⟨V',hb',i,hi⟩ := exists_simplyConnected_open V.isOpen hb
  have hconn : IsConnected (V' : Set B) := isConnected_iff_connectedSpace.mpr inferInstance
  refine ⟨x,hx,hz',V',hb',hconn,le_trans (show V' ≤ V from i) hV,fun U hu hU hj ↦ ?_⟩
  obtain ⟨D,hD,hzD,hxD,hg'⟩ := h U hu (le_trans hj i)
  obtain ⟨C⟩ := nonempty_firstImage_frameCover_tube hp hpr e c hd hc hg U hU
  refine ⟨D,hD,hzD,hxD,fun s hs ↦ ?_⟩
  obtain ⟨hbnd,htr⟩ := (hg' s hs).self_of_nhds
  exact hD.existsUnique_local_residue (contMDiff_tubeProjection hp U) e
    (isProperMap_tubeProjection hp.continuous hpr U) _ ⟨b,hu⟩ C hbnd htr

end ComplexGeometry
