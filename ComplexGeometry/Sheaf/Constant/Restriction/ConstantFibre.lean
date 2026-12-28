module

public import ComplexGeometry.Sheaf.Constant.Restriction.ConstantAlong
public import ComplexGeometry.Sheaf.DirectImage.Projection.ProjectionSections

/-!
# Cycles representing first cohomology on the fibres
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

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
  (p : C(X, B)) {P : Type} [AddCommGroup P]
  (J : InjectiveResolution (GX (TopCat.of X) P))
  {U V : Opens B}

attribute [local instance] push_leftExact push_additive enough has_ext

abbrev fibreCohomology (b : B) (G : Type) [AddCommGroup G] :=
  Hs (GX (TopCat.of (p ⁻¹' {b})) G) 1

abbrev constantCycle (b : B) (hb : b ∈ U) :
    S (firstCycles J).obj (Opens.comap p U) →+ fibreCohomology p b P :=
  constantAlong J (Trace.incl (p ⁻¹' {b})) (D := Opens.comap p U)
    (Trace.top_le_tr (show p ⁻¹' {b} ⊆ (Opens.comap p U : Set X) from
      fun x hx ↦ show p x ∈ U from (show p x = b from hx).symm ▸ hb))

set_option backward.isDefEq.respectTransparency false in
theorem constantCycle_res (e : V ≤ U) (b : B) (hb : b ∈ V)
    (z : S (firstCycles J).obj (Opens.comap p U)) :
    constantCycle p J b hb (res _ (show Opens.comap p V ≤ Opens.comap p U from fun _ h ↦ e h) z) =
      constantCycle p J b (e hb) z := by
  let hv : p ⁻¹' {b} ⊆ (Opens.comap p V : Set X) :=
    fun x hx ↦ show p x ∈ V from (show p x = b from hx).symm ▸ hb
  change constantAlong J (Trace.incl (p ⁻¹' {b})) (Trace.top_le_tr hv)
    (res _ (show Opens.comap p V ≤ Opens.comap p U from fun _ h ↦ e h) z) = _
  rw [constantAlong_res]

abbrev constantPresheaf (G : Type) [AddCommGroup G] : (TopCat.of B).Presheaf AddCommGrpCat.{0} :=
  (constantImage p G 1).obj

abbrev germProject (b : B) (hb : b ∈ U) :
    S (firstCycles J).obj (Opens.comap p U) →+ (constantPresheaf p P).stalk b :=
  ((constantPresheaf p P).germ U b hb).hom.comp (project p J U)

theorem germProject_res (e : V ≤ U) (b : B) (hb : b ∈ V)
    (z : S (firstCycles J).obj (Opens.comap p U)) :
    germProject p J b hb (res _ (show Opens.comap p V ≤ Opens.comap p U from fun _ h ↦ e h) z) =
      germProject p J b (e hb) z := by
  change (constantPresheaf p P).germ V b hb
    (project p J V (res _ _ z)) = (constantPresheaf p P).germ U b (e hb) (project p J U z)
  rw [project_res p J e]
  exact (constantPresheaf p P).germ_res_apply (homOfLE e) b hb (project p J U z)

theorem exists_germProject (b : B) (x : (constantPresheaf p P).stalk b) :
    ∃ (U : Opens B) (hb : b ∈ U) (z : S (firstCycles J).obj (Opens.comap p U)),
      germProject p J b hb z = x := by
  obtain ⟨U, hb, s, hs⟩ := (constantPresheaf p P).exists_germ_eq x
  obtain ⟨V, e, hv, z, hz⟩ := exists_local_project p J s b hb
  refine ⟨V, hv, z, ?_⟩
  change (constantPresheaf p P).germ V b hv (project p J V z) = x
  rw [hz]
  exact ((constantPresheaf p P).germ_res_apply (homOfLE e) b hv s).trans hs

end DirectImage

end ComplexGeometry
