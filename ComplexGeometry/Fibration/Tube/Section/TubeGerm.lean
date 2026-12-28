module

public import ComplexGeometry.LineBundle.Section.Restriction
public import ComplexGeometry.Fibration.Curve.PulledParameter
public import ComplexGeometry.Fibration.Tube.Filling.TubeFrame

/-!
# Detecting a section germ upstairs

A section that stays nonzero on arbitrarily small tubes has a nonzero
germ at some point of the central fibre when the projection is closed.
The value of the section at that point may still be zero.
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {L : LineCocycle E M ι}

section

variable (L) {W : Opens M} {x : M} {i : ι}

/-- The coefficient of a section in a fixed frame, extended by zero
outside the open only to give a common domain to germs. -/
def openCoeff (s : L.sectionsOn W) (i : ι) : M → ℂ :=
  Function.extend (Subtype.val : W → M) ((L.restrict W).coeff s.val i) 0

theorem openCoeff_apply (s : L.sectionsOn W) (i : ι) (x : W) :
    L.openCoeff s i x.val = L.factor (L.indexAt x.val) i x.val * s.val x := by
  unfold openCoeff
  rw [Subtype.val_injective.extend_apply]
  rfl

theorem openCoeff_eq_zero_iff (s : L.sectionsOn W) {x : W} (hi : x.val ∈ L.domain i) :
    L.openCoeff s i x.val = 0 ↔ s.val x = 0 := by
  rw [L.openCoeff_apply]
  simp [L.factor_ne_zero (L.mem_domain x.val) hi]

theorem contMDiffAt_openCoeff (s : L.sectionsOn W) (hx : x ∈ W) (hi : x ∈ L.domain i) :
    ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ (L.openCoeff s i) x := by
  let y : W := ⟨x, hx⟩
  have hyi : y ∈ (L.restrict W).domain i := hi
  have hh := ((L.restrict W).mem_sections_iff.mp s.property) i y hyi
  have hm : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ ((L.restrict W).coeff s.val i) y :=
    hh.contMDiffAt (((L.restrict W).domain i).isOpen.mem_nhds hyi)
  have hm' : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ (fun z : W ↦ L.openCoeff s i z.val) y := by
    apply hm.congr_of_eventuallyEq
    filter_upwards with z
    exact Subtype.val_injective.extend_apply _ _ z
  exact (contMDiffAt_subtype_iff (f := L.openCoeff s i) (x := y)).mp hm'

end

variable {B : Type*} [TopologicalSpace B] {p : M → B}
  (hp : Continuous p) {U V : Opens B} {b : B}

theorem exists_nonzero_germ_on_fibre (hc : IsClosedMap p) (hb : b ∈ U)
    (s : L.sectionsOn (fibreTube hp U))
    (hs : ∀ V : Opens B, ∀ j : V ≤ U, b ∈ V →
      L.restrictSections (fibreTube_mono hp j) s ≠ 0) :
    ∃ x : M, p x = b ∧ ¬ L.openCoeff s (L.indexAt x) =ᶠ[𝓝 x] 0 := by
  classical
  by_contra h
  push Not at h
  let Z : Set M := {y | ∃ hy : y ∈ fibreTube hp U, s.val ⟨y, hy⟩ = 0}
  let V : Opens M := ⟨interior Z, isOpen_interior⟩
  have hKV : p ⁻¹' {b} ⊆ (V : Set M) := by
    intro x hx
    have hpx : p x = b := by simpa using hx
    have hxU : x ∈ fibreTube hp U := by
      change p x ∈ U
      simpa [hpx] using hb
    have hzero := h x hpx
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hzero, (fibreTube hp U).isOpen.mem_nhds hxU,
      (L.domain (L.indexAt x)).isOpen.mem_nhds (L.mem_domain x)] with y hy hyU hyi
    refine ⟨hyU, ?_⟩
    apply (L.openCoeff_eq_zero_iff s hyi).mp
    exact hy
  obtain ⟨W, hbW, hWU, hWV⟩ := exists_fibreTube_le hp hc hKV hb
  apply hs W hWU hbW
  apply Subtype.ext
  funext y
  have hyV := hWV y.property
  have hyZ : y.val ∈ Z := interior_subset hyV
  obtain ⟨hyU, hyzero⟩ := hyZ
  change s.val (Opens.inclusion (fibreTube_mono hp hWU) y) = 0
  exact hyzero

end ComplexGeometry.LineCocycle
