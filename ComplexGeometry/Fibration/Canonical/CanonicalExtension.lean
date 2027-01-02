module

import ComplexGeometry.Fibration.DirectImage.Frame.RegularEvaluation
import ComplexGeometry.Fibration.Canonical.FiberExtension
public import ComplexGeometry.Fibration.Section.FiberDimension
public import ComplexGeometry.LineBundle.Sheaf.LocallyFree
public import ComplexGeometry.Fibration.DirectImage.App
public import ComplexGeometry.Fibration.Residue.FiberRestriction

/-!
# Extension of canonical powers from a direct image line

Apply evaluation to a base frame. The sections can be extended over
any tube on which the base line is trivial, if the space on the
central fiber has dimension one.
-/

public section

open CategoryTheory Function Set TopologicalSpace
open scoped ContDiff Manifold

namespace ComplexGeometry

open LineCocycle

variable {B M : Type} {E F ι : Type*}
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {p : M → B} (e : E ≃ₗ[ℂ] F × ℂ)
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  (hd : ∀ x, Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
  {A : LineCocycle ℂ B ι} {m : ℤ}
  (φ : A.moduleSheaf ≅ (holomorphicPushforward hp).obj ((canonicalLine E M).power m).moduleSheaf)

include φ

theorem fiberRestrictionFromTube_directApp_ne_zero {W : Opens B} (c : W)
    {s : A.sectionsOn W} (hs : s.val c ≠ 0) :
    fiberRestrictionFromTube e hp hd c m
      (canonicalLineEquivOn E M m _ (directApp hp φ.hom W s)) ≠ 0 := by
  have h := mt (directApp_vanish_on_regular_fiber_iff e hp φ c (fun x _ ↦ hd x) s).mp hs
  push Not at h
  obtain ⟨x, hx, hn⟩ := h
  have he : x ∈ range (fiberToTube hp c) := by rw [range_fiberToTube]; exact hx
  obtain ⟨y, rfl⟩ := he
  have hz := (fiberRestrictionFromTube_ne_zero_iff e hp hd c m
    (canonicalLineEquivOn E M m _ (directApp hp φ.hom W s)) y).mpr hn
  exact fun hzero ↦ hz (congrFun (congrArg Subtype.val hzero) y)

theorem exists_nonzero_fiberRestrictionFromTube_of_directImage (b : B) :
    ∃ (W : Opens B) (hb : b ∈ W) (s : canonicalPower E (fiberTube hp.continuous W) m),
      fiberRestrictionFromTube e hp hd ⟨b, hb⟩ m s ≠ 0 :=
  ⟨A.domain (A.indexAt b), A.mem_domain b, _,
    fiberRestrictionFromTube_directApp_ne_zero e hp hd φ ⟨b, A.mem_domain b⟩
      (A.localFrame_ne_zero le_rfl _)⟩

theorem surjective_fiberRestrictionFromTube_of_directImage {W : Opens B} (c : W)
    (hr : fiberSectionDimension e hp hd ((canonicalLine E M).power m) c.val = 1)
    {s : A.sectionsOn W} (hs : s.val c ≠ 0) :
    Surjective (fiberRestrictionFromTube e hp hd c m) := by
  rw [fiberSectionDimension_canonical] at hr
  have h := fiberRestrictionFromTube_directApp_ne_zero e hp hd φ c hs
  intro v
  obtain ⟨z, hz⟩ := (finrank_eq_one_iff_of_ne_zero' _ h).mp hr v
  exact ⟨z • canonicalLineEquivOn E M m _ (directApp hp φ.hom W s), by rw [map_smul, hz]⟩

theorem exists_tube_frame_of_directImage (hpr : IsProperMap p)
    (hc : ∀ b, IsConnected (p ⁻¹' {b})) (b : B) (hpos : 0 < fiberOrder e hp hd b) :
    ∃ (W : Opens B) (s : canonicalPower E (fiberTube hp.continuous W) m),
      b ∈ W ∧ ∀ y, s.val y ≠ 0 :=
  (exists_tube_frame_iff_nonzero_restriction e hp hd hpr hc b m hpos).mpr
    (exists_nonzero_fiberRestrictionFromTube_of_directImage e hp hd φ b)

end ComplexGeometry
