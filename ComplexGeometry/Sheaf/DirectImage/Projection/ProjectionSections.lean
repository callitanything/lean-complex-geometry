module

public import ComplexGeometry.Sheaf.Constant.Restriction.ConstantDirectImage
public import ComplexGeometry.Sheaf.Cohomology.Connecting.LocalExact

/-!
# Local presentation of sections of the first higher direct image
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology

namespace ComplexGeometry

namespace DirectImage

set_option backward.isDefEq.respectTransparency false

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
  (p : C(X, B)) {P : Type} [AddCommGroup P]
  (J : InjectiveResolution (GX (TopCat.of X) P))

attribute [local instance] push_leftExact push_additive enough has_ext

abbrev project (D : Opens B) :
    S (firstCycles J).obj (Opens.comap p D) →+ S (constantImage p P 1).obj D :=
  ((projection p J).hom.app (op D)).hom

theorem project_res {D V : Opens B} (e : V ≤ D)
    (s : S (firstCycles J).obj (Opens.comap p D)) :
    project p J V (res _ (show Opens.comap p V ≤ Opens.comap p D from fun _ h ↦ e h) s) =
      res _ e (project p J D s) := by
  change (projection p J).hom.app (op V)
      (((BaseMap.push (TopCat.ofHom p)).obj (firstCycles J)).obj.map (homOfLE e).op s) =
    (constantImage p P 1).obj.map (homOfLE e).op ((projection p J).hom.app (op D) s)
  exact ConcreteCategory.congr_hom ((projection p J).hom.naturality (homOfLE e).op) s

theorem exists_local_project {D : Opens B} (s : S (constantImage p P 1).obj D)
    (b : B) (hb : b ∈ D) :
    ∃ (V : Opens B) (e : V ≤ D), b ∈ V ∧
      ∃ z : S (firstCycles J).obj (Opens.comap p V),
        project p J V z = res _ e s := by
  obtain ⟨V, e, ⟨z, hz⟩, hbV⟩ := (TopCat.Presheaf.isLocallySurjective_iff (projection p J).hom).mp
    ((TopCat.Sheaf.isLocallySurjective_iff_epi (projection p J)).mpr (projection_epi p J)) D s b hb
  exact ⟨V, e, hbV, z, hz⟩

theorem boundary_of_project_zero {D : Opens B}
    (z : S (firstCycles J).obj (Opens.comap p D)) (hz : project p J D z = 0)
    (b : B) (hb : b ∈ D) :
    ∃ (V : Opens B) (e : V ≤ D), b ∈ V ∧
      ∃ t : S (J.cocomplex.X 0).obj (Opens.comap p V),
        (toFirstCycles J).hom.app (op (Opens.comap p V)) t =
          res _ (show Opens.comap p V ≤ Opens.comap p D from fun _ h ↦ e h) z := by
  exact exists_local_preimage (firstProjection_exact J (BaseMap.push (TopCat.ofHom p))) z hz b hb

theorem project_boundary (D : Opens B)
    (t : S (J.cocomplex.X 0).obj (Opens.comap p D)) :
    project p J D ((toFirstCycles J).hom.app (op (Opens.comap p D)) t) = 0 := by
  exact congrArg (fun k ↦ k.hom.app (op D) t) (firstProjection_zero J (BaseMap.push (TopCat.ofHom p)))

end DirectImage

end ComplexGeometry
