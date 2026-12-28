module

public import ComplexGeometry.LineBundle.Pullback.PullbackUnit
public import ComplexGeometry.LineBundle.Sheaf.TrivialModuleIso
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology

/-!
# The restriction map for the trivial line in additive coordinates
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open Filter Function Set IsManifold
open scoped ContDiff Manifold

namespace ComplexGeometry

open LineCocycle

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {M Z : Type} [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace Z] [ChartedSpace F Z] {i : Z → M}
  (hi : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ i)

set_option backward.isDefEq.respectTransparency false in
theorem trivialPullbackUnit :
    additiveSheafMap (trivialModuleIso E M).inv ≫
        additiveSheafMap ((trivial E M).pullbackUnit hi) ≫
        (BaseMap.push (TopCat.ofHom ⟨i, hi.continuous⟩)).map
          (additiveSheafMap (trivialModuleIso F Z).hom) =
      holomorphicAdditiveMap hi := by
  ext U g
  change HolomorphicFunction E U.unop at g
  change (show HolomorphicFunction F (fibreTube hi.continuous U.unop) from
    (trivialModuleIso F Z).hom.val.app (op (fibreTube hi.continuous U.unop))
      ((trivial E M).pullbackUnit hi |>.val.app U ((trivialModuleIso E M).inv.val.app U g))) = _
  ext x
  let t : (trivial E M).sectionsOn U.unop := (trivialModuleIso E M).inv.val.app U g
  let u : (trivial F Z).sectionsOn (fibreTube hi.continuous U.unop) :=
    ((trivial E M).pullbackUnit hi).val.app U t
  change (show HolomorphicFunction F _ from (trivialModuleIso F Z).hom.val.app _ u) x = _
  calc
    _ = u.val x := trivialModuleIso_hom_apply F Z u x
    _ = t.val ⟨i x, x.property⟩ := by
      change (show ((trivial E M).pullback hi).sectionsOn (fibreTube hi.continuous U.unop) from
        ((trivial E M).pullbackUnit hi).val.app U t).val x = _
      rw [pullbackUnit_app, pullbackOn_apply]
      rfl
    _ = g ⟨i x, x.property⟩ := trivialModuleIso_inv_apply E M g _
    _ = _ := rfl

end ComplexGeometry
