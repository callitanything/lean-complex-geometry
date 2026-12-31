module

public import ANNS.ChapterII.CechFirstGlobal

/-!
# Centered ordered Čech representatives of first sheaf cohomology
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology

namespace ComplexGeometry

/-- Represent a degree-one class on a cover indexed by the points,
with each point in the corresponding open. -/
theorem exists_centered_cech_one {X : TopCat.{0}} (F : AbSheaf X) (y : Hs F 1) :
    ∃ (U : X → Opens X) (_ : ∀ x, x ∈ U x) (hu : iSup U = ⊤)
      (z : A F U 1) (hz : d F U 1 z = 0), kappa F 1 hu (cl z hz) = y := by
  classical
  obtain ⟨g, hg⟩ := global_degree_one_surj_step (seq F) y
  obtain ⟨D, w, hw⟩ := global_rep F 1 g
  obtain ⟨z, hz, hzw⟩ := cl_surj w
  have hy : kappa F 1 D.total (cl z hz) = y := by
    rw [hzw, ← global_apply, hw, hg]
  choose V hV hx using D.covers
  let U : X → Opens X := V
  have hu : iSup U = ⊤ := top_unique (fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hx x⟩)
  let r : Refinement D.family U := ⟨fun x ↦ ⟨V x, hV x⟩, fun _ ↦ le_rfl⟩
  let z' : A F U 1 := pull F.obj r 1 z
  have hz' : d F U 1 z' = 0 := by
    change d F U 1 (pull F.obj r 1 z) = 0
    rw [d_pull, hz, map_zero]
  refine ⟨U, hx, hu, z', hz', ?_⟩
  have hr := kappa_refine r D.total hu (cl z hz)
  rw [cl_pull] at hr
  exact hr.trans hy

end ComplexGeometry
