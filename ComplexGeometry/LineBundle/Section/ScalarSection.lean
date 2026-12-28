module

public import ComplexGeometry.Divisor.Equation.LocalDivisibility
public import ComplexGeometry.LineBundle.Section.Trivial
public import ComplexGeometry.LineBundle.Sheaf.Module
public import ComplexGeometry.LineBundle.Section.Ratio

/-!
# Dividing a line bundle section by a scalar function

This identifies multiplication by a holomorphic function with a map
from the trivial line. Its powers live in canonically trivial lines.
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {u v : L.sections} {T H : HolomorphicFunction E M}

def scalarSection (T : HolomorphicFunction E M) : (trivial E M).sections :=
  ⟨T, mem_trivial_sections_iff.mpr T.contMDiff⟩

@[simp] theorem scalarSection_apply (x : M) : (scalarSection T).val x = T x := by
  rfl

theorem scalarSection_divides_iff :
    DividesSection (scalarSection T) u ↔ ∃ w : L.sections, u = T • w := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨L.sectionsEquivHom.symm a, ?_⟩
    apply Subtype.ext
    funext x
    have hh := congrFun (congrArg Subtype.val ha) x
    simpa [Hom.mapSections_apply, sectionsEquivHom, mul_comm] using hh.symm
  · rintro ⟨w, hw⟩
    refine ⟨L.sectionsEquivHom w, ?_⟩
    apply Subtype.ext
    funext x
    have hh := congrFun (congrArg Subtype.val hw) x
    simpa [Hom.mapSections_apply, sectionsEquivHom, mul_comm] using hh.symm

theorem pow_scalarSection_divides_iff (n : ℕ) :
    DividesSection ((trivial E M).powSection (scalarSection T) n) u ↔
      DividesSection (scalarSection (T ^ n)) u := by
  let e : ((trivial E M).power n).Iso (trivial E M) := isoOfFactorEq _ _ (by
    intro x
    filter_upwards [] with y
    simp [power, trivial])
  have he : e.sectionsEquiv ((trivial E M).powSection (scalarSection T) n) =
      scalarSection (T ^ n) := by
    apply Subtype.ext
    funext x
    simp [Iso.sectionsEquiv_apply, e, isoOfFactorEq, scalarSection, powSection]
  have h₁ : DividesSection ((trivial E M).powSection (scalarSection T) n)
      (scalarSection (T ^ n)) := ⟨e.hom, he⟩
  have h₂ : DividesSection (scalarSection (T ^ n))
      ((trivial E M).powSection (scalarSection T) n) := by
    refine ⟨e.symm.hom, ?_⟩
    apply Subtype.ext
    funext x
    simp [Hom.mapSections_apply, Iso.symm_hom_apply, e, isoOfFactorEq,
      scalarSection, powSection]
  exact ⟨fun h ↦ h₂.trans h, fun h ↦ h₁.trans h⟩

theorem divides_pow_scalarSection_iff (n : ℕ) :
    DividesSection u ((trivial E M).powSection (scalarSection T) n) ↔
      DividesSection u (scalarSection (T ^ n)) := by
  let e : ((trivial E M).power n).Iso (trivial E M) := isoOfFactorEq _ _ (by
    intro x
    filter_upwards [] with y
    simp [power, trivial])
  have he : e.sectionsEquiv ((trivial E M).powSection (scalarSection T) n) =
      scalarSection (T ^ n) := by
    apply Subtype.ext
    funext x
    simp [Iso.sectionsEquiv_apply, e, isoOfFactorEq, scalarSection, powSection]
  have h₁ : DividesSection ((trivial E M).powSection (scalarSection T) n)
      (scalarSection (T ^ n)) := ⟨e.hom, he⟩
  have h₂ : DividesSection (scalarSection (T ^ n))
      ((trivial E M).powSection (scalarSection T) n) := by
    refine ⟨e.symm.hom, ?_⟩
    apply Subtype.ext
    funext x
    simp [Hom.mapSections_apply, Iso.symm_hom_apply, e, isoOfFactorEq,
      scalarSection, powSection]
  exact ⟨fun h ↦ h.trans h₁, fun h ↦ h.trans h₂⟩

theorem DividesSection.dense_of_scalar (h : DividesSection u (scalarSection T))
    (hd : Dense {x | T x ≠ 0}) : Dense {x | u.val x ≠ 0} := by
  obtain ⟨a, ha⟩ := h
  apply hd.mono
  intro x hx hz
  have hh := congrFun (congrArg Subtype.val ha) x
  simp [Hom.mapSections_apply, hz] at hh
  exact hx hh.symm

theorem smul_injective_of_dense (hd : Dense {x | T x ≠ 0}) :
    Injective (fun w : L.sections ↦ T • w) := by
  intro a b h
  apply L.eq_of_dense hd
  intro x hx
  have hh := congrFun (congrArg Subtype.val h) x
  simp only [sections_smul_apply] at hh
  exact mul_left_cancel₀ hx hh

theorem smul_left_injective_of_dense (hd : Dense {x | u.val x ≠ 0}) :
    Injective (fun g : HolomorphicFunction E M ↦ g • u) := by
  intro a b h
  have he : scalarSection a = scalarSection b := by
    apply (trivial E M).eq_of_dense hd
    intro x hx
    have hh := congrFun (congrArg Subtype.val h) x
    simp only [sections_smul_apply] at hh
    exact mul_right_cancel₀ hx hh
  ext x
  exact congrFun (congrArg Subtype.val he) x

end ComplexGeometry.LineCocycle
