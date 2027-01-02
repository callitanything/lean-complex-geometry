module

public import ComplexGeometry.Sheaf.Derived.Presentation.FirstQuotient
import ComplexGeometry.Sheaf.Cohomology.FlasqueComparison
import ComplexGeometry.Sheaf.Constant.Restriction.ConstantDirectImage
import ComplexGeometry.Sheaf.Cohomology.Connecting.LocalExact
public import ANNS.ChapterII.CechBaseSections

/-!
# Injectivity of the first quotient comparison on the kernel of a connecting map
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
set_option maxHeartbeats 1200000

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
  {T R : ShortComplex (AbSheaf (TopCat.of X))}
  {p : C(X, B)}

attribute [local instance] push_leftExact push_additive

variable (q : FirstQuotient (BaseMap.push (TopCat.ofHom p)) T)
  (r : FirstQuotient (BaseMap.push (TopCat.ofHom p)) R) (u : T ⟶ R)
  (hT : T.ShortExact) (hR : R.ShortExact) [IsIso u.τ₁]

include hT hR

theorem map_mono :
    Mono (map q r u) := by
  have hinj (D : (Opens B)ᵒᵖ) : Function.Injective ((map q r u).hom.app D) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro s hs
    apply TopCat.Presheaf.section_ext q.obj (unop D)
    intro b hb
    have hqepi : Epi q.π := q.epi
    obtain ⟨V, e, ⟨z, hz⟩, hbV⟩ := (TopCat.Presheaf.isLocallySurjective_iff q.π.hom).mp
      ((TopCat.Sheaf.isLocallySurjective_iff_epi q.π).mpr hqepi) (unop D) s b hb
    have hmap : (map q r u).hom.app (op V) (res _ e s) = 0 := by
      have hn := ConcreteCategory.congr_hom ((map q r u).hom.naturality (homOfLE e).op) s
      change (map q r u).hom.app (op V) (res _ e s) = res _ e ((map q r u).hom.app D s) at hn
      rw [hn, hs, map_zero]
    have hr : r.π.hom.app (op V)
        (((BaseMap.push (TopCat.ofHom p)).map u.τ₃).hom.app (op V) z) = 0 := by
      have hh := congrArg (fun k ↦ k.hom.app (op V) z) (π_map q r u)
      change (map q r u).hom.app (op V) (q.π.hom.app (op V) z) = _ at hh
      rw [hz] at hh
      exact hh.symm.trans hmap
    let v : S ((BaseMap.push (TopCat.ofHom p)).obj R.X₃).obj V :=
      ((BaseMap.push (TopCat.ofHom p)).map u.τ₃).hom.app (op V) z
    obtain ⟨W, k, hbW, t, ht⟩ := exists_local_preimage r.exact v hr b hbV
    have hboundary : ∃ a : S R.X₂.obj (Opens.comap p W),
        R.g.hom.app (op (Opens.comap p W)) a =
          u.τ₃.hom.app (op (Opens.comap p W))
            (res _ (show Opens.comap p W ≤ Opens.comap p V from fun _ hx ↦ k hx) z) := by
      refine ⟨t, ?_⟩
      have hn := ConcreteCategory.congr_hom (((BaseMap.push (TopCat.ofHom p)).map u.τ₃).hom.naturality
        (homOfLE k).op) z
      exact ht.trans hn.symm
    obtain ⟨a, ha⟩ := (comparison_boundary_iff hT hR u (Opens.comap p W) _).mp hboundary
    have hzero : res _ (k.trans e) s = 0 := by
      have hq : q.π.hom.app (op W)
          (((BaseMap.push (TopCat.ofHom p)).map T.g).hom.app (op W) a) = 0 :=
        congrArg (fun k ↦ k.hom.app (op W) a) q.zero
      change q.π.hom.app (op W) (T.g.hom.app (op (Opens.comap p W)) a) = 0 at hq
      rw [ha] at hq
      change q.π.hom.app (op W) (res ((BaseMap.push (TopCat.ofHom p)).obj T.X₃).obj k z) = 0 at hq
      have hn := ConcreteCategory.congr_hom (q.π.hom.naturality (homOfLE k).op) z
      change q.π.hom.app (op W) (res _ k z) = res _ k (q.π.hom.app (op V) z) at hn
      change q.π.hom.app (op V) z = res q.obj.obj e s at hz
      rw [hn, hz, res_res] at hq
      exact hq
    apply TopCat.Presheaf.germ_ext q.obj.obj W hbW (homOfLE (k.trans e)) (homOfLE (k.trans e))
    change res _ (k.trans e) s = res _ (k.trans e) 0
    rw [map_zero]
    exact hzero
  constructor
  intro A f g hfg
  ext D t
  apply hinj D
  exact ConcreteCategory.congr_hom (congrArg (fun k ↦ k.hom.app D) hfg) t

end DirectImage.FirstQuotient

end ComplexGeometry
