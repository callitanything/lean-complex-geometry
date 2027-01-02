module

import ComplexGeometry.Sheaf.Function.HolomorphicValues
public import ComplexGeometry.Sheaf.Constant.Holomorphic.ConstantHolomorphicClass
import ComplexGeometry.Sheaf.Cohomology.DegreeOne.FirstCechRepresentative
import ComplexGeometry.Sheaf.Period.Primitive.PrimitiveEvaluation
import ComplexGeometry.Sheaf.Comparison.Real.CechRealInjection

/-!
# Holomorphic primitives of a locally constant class with zero image
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology
open Filter Function Set IsManifold
open scoped ContDiff Manifold

namespace ComplexGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ, E) ∞ X] {P : Type} [AddCommGroup P]

set_option backward.isDefEq.respectTransparency false in
theorem exists_holomorphic_primitive_of_class_eq_zero (a : P →+ ℂ)
    (x : Hs (GX (TopCat.of X) P) 1) (h : constantHolomorphicClass E X a 1 x = 0) :
    ∃ (U : X → Opens X) (_ : ∀ i, i ∈ U i) (hu : iSup U = ⊤)
      (z : A (GX (TopCat.of X) P) U 1) (hz : d (GX (TopCat.of X) P) U 1 z = 0),
      kappa (GX (TopCat.of X) P) 1 hu (cl z hz) = x ∧
      ∃ g : ∀ i, HolomorphicFunction E (U i),
        ∀ (V : Opens X) (i j : X) (hi : V ≤ U i) (hj : V ≤ U j) (v : V),
          g j ⟨v.val, hj v.property⟩ - g i ⟨v.val, hi v.property⟩ =
            a ((edge (GX (TopCat.of X) P).obj U z i j hi hj).val v) := by
  obtain ⟨U, hU, hu, z, hz, hzx⟩ := exists_centered_cech_one (GX (TopCat.of X) P) x
  let φ := constantToHolomorphic E X a
  let F := holomorphicAdditiveSheaf E X
  have hclosed : d F U 1 (cm U φ 1 z) = 0 := by rw [d_cm, hz, map_zero]
  have hzero : kappa F 1 hu (cl (cm U φ 1 z) hclosed) = 0 := by
    rw [← cl_cm, kappa_natural]
    exact hzx ▸ h
  have hz' : cl (cm U φ 1 z) hclosed = 0 := by
    apply degree_one_inj F hu
    simpa only [map_zero] using hzero
  obtain ⟨u, he⟩ := (cl_zero_iff _ _).mp hz'
  refine ⟨U, hU, hu, z, hz, hzx, ?_⟩
  refine ⟨fun i ↦ point F.obj U u i le_rfl, ?_⟩
  intro V i j hi hj v
  exact (holomorphicValues_extends E X a).primitive_sub he V i j hi hj v

end ComplexGeometry
