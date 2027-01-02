module

import ComplexGeometry.Sheaf.Constant.Restriction.ConstantRationalPullback
public import ANNS.ChapterII.CechBaseSingular
public import ComplexGeometry.Topology.Cohomology.Rational.RationalPullback
import ComplexGeometry.Topology.Cohomology.Rational.RationalSheafComparison

/-!
# Transfer of surjectivity and bijectivity to constant-sheaf cohomology
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open Filter Function Set IsManifold
open scoped ContDiff Manifold

namespace ComplexGeometry

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [T2Space X] [ParacompactSpace X] [T2Space Y] [ParacompactSpace Y]
  (hx : LocallyContractibleSpace X) (hy : LocallyContractibleSpace Y)
  (f : C(Y, X)) {n : ℕ}

include hx hy

theorem surjective_pullConstant_of_rationalPullback
    (h : Surjective (RationalCohomology.pullback f n)) :
    Surjective (BaseMap.pullConstant (TopCat.ofHom f) ℚ n) := by
  intro y
  obtain ⟨x, hx'⟩ := h (RationalCohomology.sheafEquiv hy n y)
  refine ⟨(RationalCohomology.sheafEquiv hx n).symm x, ?_⟩
  apply (RationalCohomology.sheafEquiv hy n).injective
  rw [(RationalCohomology.sheafEquiv_pullConstant hx hy f), AddEquiv.apply_symm_apply, hx']

theorem bijective_pullConstant_of_rationalPullback
    (h : Bijective (RationalCohomology.pullback f n)) :
    Bijective (BaseMap.pullConstant (TopCat.ofHom f) ℚ n) := by
  exact ⟨injective_pullConstant_of_rationalPullback hx hy f h.1,
    surjective_pullConstant_of_rationalPullback hx hy f h.2⟩

end ComplexGeometry
