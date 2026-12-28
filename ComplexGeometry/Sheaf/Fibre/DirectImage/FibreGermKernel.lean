module

public import ComplexGeometry.Sheaf.Constant.Restriction.ConstantFibre
public import ComplexGeometry.Sheaf.Cohomology.Compact.CompactConstant
public import ComplexGeometry.Fibration.Curve.PulledParameter

/-!
# Vanishing of germs and restriction to a proper fibre
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology

namespace ComplexGeometry

namespace DirectImage

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
  (p : C(X, B)) {P : Type} [AddCommGroup P]
  (J : InjectiveResolution (GX (TopCat.of X) P))
  {U V : Opens B}

attribute [local instance] push_leftExact push_additive enough has_ext

variable [T2Space X] (hp : IsProperMap p)

include hp

/-- A cycle restricts to zero on the fibre precisely when its projection
vanishes in the stalk of the first higher direct image. -/
theorem germProject_eq_zero_iff (b : B) (hb : b ∈ U)
    (z : S (firstCycles J).obj (Opens.comap p U)) :
    germProject p J b hb z = 0 ↔ constantCycle p J b hb z = 0 := by
  let K : Set X := p ⁻¹' {b}
  have hK : IsCompact K := hp.isCompact_preimage isCompact_singleton
  have hKU : K ⊆ (Opens.comap p U : Set X) := by
    intro x hx
    change p x ∈ U
    rw [show p x = b from hx]
    exact hb
  constructor
  · intro hz
    change (constantPresheaf p P).germ U b hb (project p J U z) = 0 at hz
    have hg : (constantPresheaf p P).germ U b hb (project p J U z) =
        (constantPresheaf p P).germ U b hb 0 := by
      simpa only [map_zero] using hz
    obtain ⟨V, hV, i, j, he⟩ := (constantPresheaf p P).germ_eq b hb hb _ _ hg
    have hproj : project p J V (res _ (show Opens.comap p V ≤ Opens.comap p U from
        fun _ hx ↦ i.le hx) z) = 0 := by
      rw [project_res]
      exact he.trans (map_zero _)
    obtain ⟨W, e, hW, t, ht⟩ := boundary_of_project_zero p J _ hproj b hV
    apply (constantAlong_eq_zero_iff hK J hKU z).mpr
    refine ⟨Opens.comap p W, ?_, ?_, t, ?_⟩
    · intro x hx
      change p x ∈ W
      rw [show p x = b from hx]
      exact hW
    · intro x hx
      exact i.le (e hx)
    · rw [ht, res_res]
  · intro hz
    obtain ⟨V, hKV, e, t, ht⟩ := (constantAlong_eq_zero_iff hK J hKU z).mp hz
    obtain ⟨W, hW, hWU, hWV⟩ := exists_fibreTube_le p.continuous hp.isClosedMap hKV hb
    let t' : S (J.cocomplex.X 0).obj (Opens.comap p W) := res _ hWV t
    have ht' : (toFirstCycles J).hom.app (op (Opens.comap p W)) t' =
        res _ (show Opens.comap p W ≤ Opens.comap p U from fun _ hx ↦ hWU hx) z := by
      have hn := ConcreteCategory.congr_hom ((toFirstCycles J).hom.naturality (homOfLE hWV).op) t
      change (toFirstCycles J).hom.app (op (Opens.comap p W)) t' = res _ hWV
        ((toFirstCycles J).hom.app (op V) t) at hn
      rw [hn, ht, res_res]
      rfl
    have hproj : project p J W (res _ (show Opens.comap p W ≤ Opens.comap p U from
        fun _ hx ↦ hWU hx) z) = 0 := by
      rw [← ht']
      exact project_boundary p J W t'
    have hg := (constantPresheaf p P).germ_res_apply (homOfLE hWU) b hW (project p J U z)
    change (constantPresheaf p P).germ U b hb (project p J U z) = 0
    rw [← hg]
    change (constantPresheaf p P).germ W b hW (res _ hWU (project p J U z)) = 0
    rw [← project_res p J hWU z, hproj, map_zero]

theorem germProject_eq_iff (b : B) (hu : b ∈ U) (hv : b ∈ V)
    (z : S (firstCycles J).obj (Opens.comap p U))
    (w : S (firstCycles J).obj (Opens.comap p V)) :
    germProject p J b hu z = germProject p J b hv w ↔
      constantCycle p J b hu z = constantCycle p J b hv w := by
  let W : Opens B := U ⊓ V
  have hb : b ∈ W := ⟨hu, hv⟩
  let z' := res _ (show Opens.comap p W ≤ Opens.comap p U from fun _ hx ↦ hx.1) z
  let w' := res _ (show Opens.comap p W ≤ Opens.comap p V from fun _ hx ↦ hx.2) w
  have hz : germProject p J b hb z' = germProject p J b hu z := germProject_res p J inf_le_left b hb z
  have hw : germProject p J b hb w' = germProject p J b hv w := germProject_res p J inf_le_right b hb w
  have hzc : constantCycle p J b hb z' = constantCycle p J b hu z := constantCycle_res p J inf_le_left b hb z
  have hwc : constantCycle p J b hb w' = constantCycle p J b hv w := constantCycle_res p J inf_le_right b hb w
  simpa only [map_sub, sub_eq_zero, hz, hw, hzc, hwc] using
    (germProject_eq_zero_iff p J hp b hb (z' - w'))

end DirectImage

end ComplexGeometry
