module

import ComplexGeometry.Sheaf.Fiber.DirectImage.FiberGermKernel
import ComplexGeometry.Sheaf.Fiber.DirectImage.FiberGermLift
public import ComplexGeometry.Sheaf.Constant.Restriction.ConstantFiber

/-!
# Proper base change in degree one with constant coefficients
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

variable [T2Space X] (hp : IsProperMap p) (b : B)

include hp

theorem exists_properFiberEquiv :
    ∃ e : (constantPresheaf p P).stalk b ≃+ fiberCohomology p b P,
      ∀ (U : Opens B) (hb : b ∈ U) (z : S (firstCycles J).obj (Opens.comap p U)),
        e (germProject p J b hb z) = constantCycle p J b hb z := by
  classical
  choose W hw z hz using fun x : (constantPresheaf p P).stalk b ↦ exists_germProject p J b x
  let f (x : (constantPresheaf p P).stalk b) := constantCycle p J b (hw x) (z x)
  have hf (x : (constantPresheaf p P).stalk b) {V : Opens B} (hv : b ∈ V)
      (w : S (firstCycles J).obj (Opens.comap p V)) (he : germProject p J b hv w = x) :
      f x = constantCycle p J b hv w := by
    apply (germProject_eq_iff p J hp b (hw x) hv (z x) w).mp
    exact (hz x).trans he.symm
  let A : (constantPresheaf p P).stalk b →+ fiberCohomology p b P := {
    toFun := f
    map_zero' := by
      exact (germProject_eq_zero_iff p J hp b (hw 0) (z 0)).mp (hz 0)
    map_add' := by
      intro x y
      let V := W x ⊓ W y
      have hv : b ∈ V := ⟨hw x, hw y⟩
      let zx := res _ (show Opens.comap p V ≤ Opens.comap p (W x) from fun _ h ↦ h.1) (z x)
      let zy := res _ (show Opens.comap p V ≤ Opens.comap p (W y) from fun _ h ↦ h.2) (z y)
      have hx : germProject p J b hv zx = x := (germProject_res p J inf_le_left b hv (z x)).trans (hz x)
      have hy : germProject p J b hv zy = y := (germProject_res p J inf_le_right b hv (z y)).trans (hz y)
      have hxy : germProject p J b hv (zx + zy) = x + y := by rw [map_add, hx, hy]
      rw [hf (x + y) hv (zx + zy) hxy, map_add, ← hf x hv zx hx, ← hf y hv zy hy] }
  have hbij : Function.Bijective A := by
    constructor
    · intro x y hxy
      apply (germProject_eq_iff p J hp b (hw x) (hw y) (z x) (z y)).mpr at hxy
      exact (hz x).symm.trans (hxy.trans (hz y))
    · intro y
      obtain ⟨V, hv, w, hw'⟩ := exists_constantCycle p J hp b y
      refine ⟨germProject p J b hv w, ?_⟩
      exact (hf _ hv w rfl).trans hw'
  refine ⟨AddEquiv.ofBijective A hbij, ?_⟩
  intro V hv w
  exact hf _ hv w rfl

/-- No local contractibility of the fiber or local triviality of the map is
needed. The target is sheaf cohomology on the actual topological fiber. -/
def properFiberEquiv :
    (constantPresheaf p P).stalk b ≃+ fiberCohomology p b P :=
  (exists_properFiberEquiv p J hp b).choose

theorem properFiberEquiv_germProject (hb : b ∈ U) (z : S (firstCycles J).obj (Opens.comap p U)) :
    properFiberEquiv p J hp b (germProject p J b hb z) = constantCycle p J b hb z := by
  exact (exists_properFiberEquiv p J hp b).choose_spec U hb z

def constantValue (hb : b ∈ U) :
    S (constantImage p P 1).obj U →+ fiberCohomology p b P :=
  (properFiberEquiv p J hp b).toAddMonoidHom.comp ((constantPresheaf p P).germ U b hb).hom

theorem constantValue_project (hb : b ∈ U) (z : S (firstCycles J).obj (Opens.comap p U)) :
    constantValue p J hp b hb (project p J U z) = constantCycle p J b hb z := by
  exact properFiberEquiv_germProject p J hp b hb z

theorem constantValue_res (e : V ≤ U) (hb : b ∈ V) (s : S (constantImage p P 1).obj U) :
    constantValue p J hp b hb (res _ e s) = constantValue p J hp b (e hb) s := by
  change properFiberEquiv p J hp b ((constantPresheaf p P).germ V b hb (res _ e s)) = _
  have hg := (constantPresheaf p P).germ_res_apply (homOfLE e) b hb s
  change (constantPresheaf p P).germ V b hb (res _ e s) =
    (constantPresheaf p P).germ U b (e hb) s at hg
  exact congrArg (properFiberEquiv p J hp b) hg

end DirectImage

end ComplexGeometry
