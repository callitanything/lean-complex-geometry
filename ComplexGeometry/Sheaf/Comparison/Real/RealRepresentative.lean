module

import ComplexGeometry.Sheaf.Comparison.Real.ImaginaryCorrection
import ComplexGeometry.Sheaf.Comparison.Real.CechRefinement
public import ComplexGeometry.Sheaf.Comparison.Real.RealPeriodImage
public import ComplexGeometry.Sheaf.Comparison.Real.CechScalar
import ComplexGeometry.Sheaf.Cohomology.DegreeOne.FirstCechRepresentative

/-!
# Real periods represented by imaginary coboundaries on refinements
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology Module
open ANNS.ChapterII

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {U : X → Opens X}

theorem exists_imaginary_correction_of_mem_realPeriodImage (hu : iSup U = ⊤)
    {z : A (holomorphicAdditiveSheaf E X) U 1} (hz : d (holomorphicAdditiveSheaf E X) U 1 z = 0)
    (h : holomorphicCechClass hu hz ∈ realPeriodImage E X 1) :
    ∃ (V : X → Opens X) (_ : iSup V = ⊤) (r : Refinement (X := TopCat.of X) U V)
      (g : ∀ i, HolomorphicFunction E (V i)),
      ∀ (W : Opens X) (i j : X) (hi : W ≤ V i) (hj : W ≤ V j) (v : W),
        (holomorphicEdge (pull (holomorphicAdditiveSheaf E X).obj r 1 z) i j hi hj v).im =
          (g j ⟨v.val,hj v.property⟩ - g i ⟨v.val,hi v.property⟩).im := by
  let G := GX (TopCat.of X) ℝ
  obtain ⟨y,hy⟩ := (mem_realPeriodImage_iff E X 1 _).mp h
  obtain ⟨D,hD,hd,t,ht,he⟩ := exists_centered_cech_one G y
  have hcov (i : X) : ∃ j, i ∈ U j :=
    Opens.mem_iSup.mp (show i ∈ iSup U by rw [hu]; trivial)
  choose r hr using hcov
  let V := fun i ↦ U (r i) ⊓ D i
  have hv : iSup V = ⊤ :=
    top_unique fun i _ ↦ Opens.mem_iSup.mpr ⟨i,hr i,hD i⟩
  let R : Refinement (X := TopCat.of X) U V := ⟨r,fun _ ↦ inf_le_left⟩
  let S : Refinement (X := TopCat.of X) D V := ⟨id,fun _ ↦ inf_le_right⟩
  refine ⟨V,hv,R,?_⟩
  have hS : d G V 1 (pull G.obj S 1 t) = 0 := by rw [d_pull S t,ht,map_zero]
  apply exists_imaginary_correction_of_real_cocycle hv (pull_holomorphicCochain_closed R hz) hS
  rw [holomorphicCechClass_pull R hu hv hz,← cl_pull S t ht,kappa_refine S hd hv,he,hy]

end ComplexGeometry
