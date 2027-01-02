module

public import ComplexGeometry.Sheaf.Derived.Presentation.FirstQuotient
import ComplexGeometry.Sheaf.Cohomology.FlasqueComparison
import ComplexGeometry.Sheaf.Constant.Restriction.ConstantDirectImage
public import ANNS.ChapterII.CechBaseSections
public import Mathlib.Topology.Sheaves.Flasque

/-!
# Surjectivity of the first quotient comparison for a flasque middle term
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology

namespace ComplexGeometry

namespace DirectImage.FirstQuotient

set_option backward.isDefEq.respectTransparency false

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
  {T R : ShortComplex (AbSheaf (TopCat.of X))}
  {p : C(X, B)}

attribute [local instance] push_leftExact push_additive

variable (q : FirstQuotient (BaseMap.push (TopCat.ofHom p)) T)
  (r : FirstQuotient (BaseMap.push (TopCat.ofHom p)) R) (u : T ⟶ R)
  (hT : T.ShortExact) (hR : R.ShortExact) [IsIso u.τ₁]

include hT hR

theorem map_epi (hf : TopCat.Sheaf.IsFlasque T.X₂) :
    Epi (map q r u) := by
  let : Epi r.π := r.epi
  apply (TopCat.Sheaf.isLocallySurjective_iff_epi (map q r u)).mp
  apply (TopCat.Presheaf.isLocallySurjective_iff (map q r u).hom).mpr
  intro U s b hb
  obtain ⟨V, e, ⟨z, hz⟩, hv⟩ := (TopCat.Presheaf.isLocallySurjective_iff r.π.hom).mp
    ((TopCat.Sheaf.isLocallySurjective_iff_epi r.π).mpr r.epi) U s b hb
  obtain ⟨t, w, hw⟩ := comparison_lift hT hR u (Opens.comap p V) hf z
  refine ⟨V, e, ⟨q.π.hom.app (op V) t, ?_⟩, hv⟩
  have hm := ConcreteCategory.congr_hom (congrArg (fun k ↦ k.hom.app (op V)) (π_map q r u)) t
  change (map q r u).hom.app (op V) (q.π.hom.app (op V) t) =
    r.π.hom.app (op V) (u.τ₃.hom.app (op (Opens.comap p V)) t) at hm
  rw [hm, ← hz]
  have hz0 := ConcreteCategory.congr_hom (congrArg (fun k ↦ k.hom.app (op V)) r.zero) w
  change r.π.hom.app (op V) (R.g.hom.app (op (Opens.comap p V)) w) = 0 at hz0
  rw [hw, map_sub] at hz0
  exact (sub_eq_zero.mp hz0).symm

end DirectImage.FirstQuotient

end ComplexGeometry
