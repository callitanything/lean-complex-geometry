module

public import ComplexGeometry.Fibration.DirectImage.Frame.DirectFrame
import ComplexGeometry.Fibration.Section.FiberCoefficient
public import ComplexGeometry.Fibration.Section.FiberDimension
import ComplexGeometry.Fibration.DirectImage.Frame.RegularEvaluation
public import ComplexGeometry.Fibration.Canonical.Restriction.RegularLineRestriction
import ComplexGeometry.LineBundle.Section.Identity
import ComplexGeometry.Manifold.Submersion.SubmersionSection

/-!
# Generation on the regular locus

A single tube section whose restriction generates on each fiber is
a basis over the base. In particular one can start with a separate
extension on a neighborhood of each base point and shrink its domain.
-/

public section

open CategoryTheory Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {M B : Type} {E F D ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [TopologicalSpace B] [ChartedSpace D B] [IsManifold 𝓘(ℂ, D) ∞ B]
  {p : M → B} (e : E ≃ₗ[ℂ] F × D)
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, D) ∞ p)
  {K : LineCocycle E M ι} {U V : Opens B}

variable (hd : ∀ (b : U) (x : M), p x = b.val →
    Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, D) p x))
  (hr : ∀ b : U, let C := regularFiberAtlas e hp b.val (hd b)
                 letI := C.chartedSpace
                 letI := C.isManifold
                 Module.finrank ℂ (K.pullback C.contMDiff_val).sections = 1)

include hr in
theorem isDirectFrame_of_ne_zero_on_fibers
    (s : K.sectionsOn (fiberTube hp.continuous U))
    (hs : ∀ b : U, ∃ x, tubeProjection hp.continuous U x = b ∧ s.val x ≠ 0) :
    IsDirectFrame hp s := by
  intro V i
  let t := K.restrictSections (fiberTube_mono hp.continuous i) s
  have ht (b : V) : ∃ x, tubeProjection hp.continuous V x = b ∧ t.val x ≠ 0 := by
    obtain ⟨x, hx, hx'⟩ := hs (Opens.inclusion i b)
    let y : ↥(p ⁻¹' {b.val}) := ⟨x.val, congrArg Subtype.val hx⟩
    exact ⟨fiberToTube hp b y, tubeProjection_fiberToTube hp b y, hx'⟩
  constructor
  · intro f g h
    ext b
    obtain ⟨x, hx, hn⟩ := ht b
    have h' := congrFun (congrArg Subtype.val h) x
    change f (tubeProjection hp.continuous V x) * t.val x =
      g (tubeProjection hp.continuous V x) * t.val x at h'
    rw [hx] at h'
    exact mul_right_cancel₀ hn h'
  · intro v
    choose f hf using fun b : V ↦ exists_coefficient_on_regular_fiber e hp b
      (hd (Opens.inclusion i b)) (hr (Opens.inclusion i b)) (ht b) v
    have heq (x) : v.val x = f (tubeProjection hp.continuous V x) * t.val x := hf _ x rfl
    have hf' : ContMDiff 𝓘(ℂ, D) 𝓘(ℂ) ∞ f := by
      intro b
      obtain ⟨x, hx, hn⟩ := ht b
      rw [← hx]
      exact contMDiffAt_of_fiber_coefficient e (contMDiff_tubeProjection hp V)
        heq hn (surjective_mfderiv_tubeProjection hp x
          (hd (Opens.inclusion i b) x.val (congrArg Subtype.val hx)))
    exact ⟨⟨f, hf'⟩, Subtype.ext (funext fun x ↦ (heq x).symm)⟩

include hr in
theorem exists_directFrame_of_ne_zero_on_fiber
    (s : K.sectionsOn (fiberTube hp.continuous U)) (b : U)
    (hs : ∃ x, tubeProjection hp.continuous U x = b ∧ s.val x ≠ 0) :
    ∃ (W : Opens B) (i : W ≤ U), b.val ∈ W ∧
      IsDirectFrame hp (K.restrictSections (fiberTube_mono hp.continuous i) s) := by
  have hop := isOpenMap_of_surjective_mfderiv e (contMDiff_tubeProjection hp U)
    (fun x ↦ surjective_mfderiv_tubeProjection hp x
      (hd (tubeProjection hp.continuous U x) x.val rfl))
  let f := Subtype.val ∘ tubeProjection hp.continuous U
  let W : Opens B := ⟨f '' {x | s.val x ≠ 0},
    (U.isOpen.isOpenMap_subtypeVal.comp hop) _ ((K.restrict _).isOpen_nonzero s)⟩
  have i : W ≤ U := by
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  refine ⟨W, i, ?_, isDirectFrame_of_ne_zero_on_fibers e hp
    (fun c ↦ hd (Opens.inclusion i c)) (fun c ↦ hr (Opens.inclusion i c)) _ ?_⟩
  · obtain ⟨x, hx, hn⟩ := hs
    exact ⟨x, hn, congrArg Subtype.val hx⟩
  · rintro ⟨_, x, hn, rfl⟩
    exact ⟨⟨x.val, ⟨x, hn, rfl⟩⟩, rfl, hn⟩

variable (K)

/-- Rank one on the fibers and local extensions of a nonzero section
suffice to construct the direct image line, in any base dimension. -/
theorem exists_directImageLine_of_nonzero_restrictions
    (hd : ∀ x, Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, D) p x))
    (hr : ∀ b, fiberSectionDimension e hp hd K b = 1)
    (hs : ∀ b : B, ∃ (U : Opens B) (hb : b ∈ U)
      (s : K.sectionsOn (fiberTube hp.continuous U)),
      K.restrictToRegularFiber e hp ⟨b, hb⟩ (fun x _ ↦ hd x) s ≠ 0) :
    ∃ A : LineCocycle D B B, Nonempty (A.moduleSheaf ≅
      (holomorphicPushforward hp).obj K.moduleSheaf) := by
  apply (exists_directImageLine_iff hp K).mpr
  intro b
  obtain ⟨U, hb, s, hn⟩ := hs b
  obtain ⟨W, i, hw, h⟩ := exists_directFrame_of_ne_zero_on_fiber e hp
    (fun (_ : U) x _ ↦ hd x) (fun c ↦ hr c.val) s ⟨b, hb⟩
    ((K.restrictToRegularFiber_ne_zero_iff e hp ⟨b, hb⟩ _ s).mp hn)
  exact ⟨W, hw, _, h⟩

/-- On a curve the nonzero extensions are also necessary, by regular
division at each base point. The isomorphism has the evaluation direction. -/
theorem exists_directImageLine_iff_nonzero_restrictions
    {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
    {p : M → B} (e : E ≃ₗ[ℂ] F × ℂ)
    (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
    (hd : ∀ x, Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
    (hr : ∀ b, fiberSectionDimension e hp hd K b = 1) :
    (∃ A : LineCocycle ℂ B B, Nonempty (A.moduleSheaf ≅
      (holomorphicPushforward hp).obj K.moduleSheaf)) ↔
    ∀ b : B, ∃ (U : Opens B) (hb : b ∈ U)
      (s : K.sectionsOn (fiberTube hp.continuous U)),
      K.restrictToRegularFiber e hp ⟨b, hb⟩ (fun x _ ↦ hd x) s ≠ 0 := by
  refine ⟨?_, exists_directImageLine_of_nonzero_restrictions e hp K hd hr⟩
  rintro ⟨A, ⟨φ⟩⟩ b
  let U := A.domain (A.indexAt b)
  let c : U := ⟨b, A.mem_domain b⟩
  let s := A.localFrame (le_refl U)
  refine ⟨U, c.property, directApp hp φ.hom U s,
    (K.restrictToRegularFiber_ne_zero_iff e hp c _ _).mpr ?_⟩
  by_contra! h
  exact A.localFrame_ne_zero (le_refl U) c
    ((directApp_vanish_on_regular_fiber_iff e hp φ c (fun x _ ↦ hd x) s).mp h)

end ComplexGeometry.LineCocycle
