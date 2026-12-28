module

public import ANNS.ChapterII.CechGlobalComparison

/-!
# Representing a sheaf class together with a primitive after changing coefficients
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison

namespace ComplexGeometry

variable {X : TopCat.{0}} [T2Space X] [ParacompactSpace X] {F G : AbSheaf X}

/-- A representative and a cochain on the same point-indexed cover.
Only the image of this class has to vanish in the target. -/
theorem exists_centered_cech_primitive (u : F ⟶ G) (n : ℕ)
    (y : Hs F (n+1)) (hG : Sheaf.H.map u (n+1) y = 0) :
    ∃ (U : X → Opens X) (_ : ∀ x, x ∈ U x) (hu : iSup U = ⊤)
      (z : A F U (n+1)) (hz : d F U (n+1) z = 0), kappa F (n+1) hu (cl z hz) = y ∧
      ∃ b : A G U n, d G U n b = cm U u (n+1) z := by
  classical
  obtain ⟨g,hg⟩ := (global_bijective F (n+1)).2 y
  obtain ⟨D,w,hw⟩ := global_rep F (n+1) g
  obtain ⟨z,hz,rfl⟩ := cl_surj w
  have hy : kappa F (n+1) D.total (cl z hz) = y := by
    rw [← global_apply,hw,hg]
  have h₁ : d G D.family (n+1) (cm D.family u (n+1) z) = 0 := by
    rw [d_cm,hz,map_zero]
  have h₂ : leg G.obj (n+1) D.total (cl _ h₁) = 0 := by
    apply (global_bijective G (n+1)).1
    rw [map_zero,global_apply,← cl_cm u z hz,kappa_natural,hy,hG]
  obtain ⟨C,r,hr⟩ := global_zero_refine G (n+1) D.total _ h₂
  rw [cl_pull] at hr
  obtain ⟨b,hb⟩ := (cl_zero_iff _ _).mp hr
  choose V hV hx using C.covers
  let U : X → Opens X := V
  have hu : iSup U = ⊤ := top_unique fun x _ ↦ Opens.mem_iSup.mpr ⟨x,hx x⟩
  let s : Refinement C.family U := ⟨fun x ↦ ⟨V x,hV x⟩,fun _ ↦ le_rfl⟩
  refine ⟨U,hx,hu,pull F.obj s (n+1) (pull F.obj r (n+1) z),
    by rw [d_pull s _,d_pull r _,hz,map_zero,map_zero],?_,pull G.obj s n b,?_⟩
  · have hr' := kappa_refine r D.total C.total (cl z hz)
    have hs' := kappa_refine s C.total hu (onH F.obj r (n+1) (cl z hz))
    rw [cl_pull] at hr'
    rw [cl_pull,cl_pull] at hs'
    exact hs'.trans (hr'.trans hy)
  · rw [d_pull s b,hb,cm_pull,cm_pull]

end ComplexGeometry
