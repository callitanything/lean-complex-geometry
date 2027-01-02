module

import ComplexGeometry.Sheaf.Comparison.Real.RealCocycle
public import ComplexGeometry.Sheaf.Comparison.Real.ImaginaryPrimitive
public import ComplexGeometry.Sheaf.Comparison.Real.RealPeriodImage

/-!
# Recognizing a real period after a holomorphic change of primitives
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
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {U : X → Opens X}

omit [IsManifold 𝓘(ℂ,E) ∞ X] in
set_option backward.isDefEq.respectTransparency false in
theorem exists_holomorphic_boundary_with_edges
    (g : ∀ i, HolomorphicFunction E (U i)) :
    ∃ u : A (holomorphicAdditiveSheaf E X) U 0,
      ∀ (W : Opens X) (i j : X) (hi : W ≤ U i) (hj : W ≤ U j) (v : W),
      holomorphicEdge (d (holomorphicAdditiveSheaf E X) U 0 u) i j hi hj v =
        g j ⟨v.val,hj v.property⟩ - g i ⟨v.val,hi v.property⟩ := by
  let F := holomorphicAdditiveSheaf E X
  let u : A F U 0 := fun t ↦ res F.obj
    (show meet (X := TopCat.of X) U t ≤ U (t 0) from fun _ h ↦ h 0) (g (t 0))
  refine ⟨u,fun W i j hi hj v ↦ ?_⟩
  exact congrArg (fun q : HolomorphicFunction E W ↦ q v)
    (delta_zero F.obj U u i j hi hj)

private theorem subtract_boundary {Y : TopCat.{0}} {ι : Type}
    {V : ι → Opens Y} {F : AbSheaf Y} (z : A F V 1) (hz : d F V 1 z = 0)
    (u : A F V 0) : ∃ hw : d F V 1 (z - d F V 0 u) = 0,
      cl (z - d F V 0 u) hw = cl z hz := by
  have hd : d F V 1 (d F V 0 u) = 0 := coboundary_sq F.obj V 0 u
  have hc : cl (d F V 0 u) hd = 0 := (cl_zero_iff (d F V 0 u) hd).mpr ⟨u,rfl⟩
  have hw : d F V 1 (z - d F V 0 u) = 0 := by rw [map_sub,hz,hd,sub_self]
  refine ⟨hw,?_⟩
  rw [cl_sub z (d F V 0 u) hz hd,hc,sub_zero]

/-- Only the imaginary parts must agree. The difference of the local
primitives is taken in the order of the ordered Čech differential. -/
theorem mem_realPeriodImage_of_imaginary_coboundary (hu : iSup U = ⊤)
    {z : A (holomorphicAdditiveSheaf E X) U 1} (hz : d (holomorphicAdditiveSheaf E X) U 1 z = 0)
    (g : ∀ i, HolomorphicFunction E (U i))
    (h : ∀ (W : Opens X) (i j : X) (hi : W ≤ U i) (hj : W ≤ U j) (v : W),
      (holomorphicEdge z i j hi hj v).im =
        (g j ⟨v.val,hj v.property⟩ - g i ⟨v.val,hi v.property⟩).im) :
    kappa (holomorphicAdditiveSheaf E X) 1 hu (cl z hz) ∈ realPeriodImage E X 1 := by
  let F := holomorphicAdditiveSheaf E X
  obtain ⟨u,hu'⟩ := exists_holomorphic_boundary_with_edges g
  obtain ⟨hw,he⟩ := subtract_boundary (F := F) z hz u
  rw [← he]
  refine mem_realPeriodImage_of_im_eq_zero (E := E) hu (z := z - d F U 0 u) hw ?_
  intro W i j hi hj v
  have hv := hu' W i j hi hj v
  change (holomorphicEdge z i j hi hj v - holomorphicEdge (d F U 0 u) i j hi hj v).im = 0
  rw [Complex.sub_im,hv,h W i j hi hj v,sub_self]

end ComplexGeometry
