module

public import ComplexGeometry.Surface.Bielliptic.Group.Data
public import ComplexGeometry.Torus.Quotient
public import ComplexGeometry.Manifold.Canonical.Descent.StandardVolume
public import ComplexGeometry.Algebra.GroupAction.PairIteration

/-!
# Free actions on the product torus of a bi-elliptic surface
-/

@[expose] public noncomputable section

open Function
open scoped Manifold ContDiff

namespace ComplexGeometry.BiellipticData

variable {n m : ℕ} (d : BiellipticData n m)

/-- The product of the two elliptic curves, with its lattice quotient charts. -/
abbrev Product := AddAction.orbitRel.Quotient d.lattice (ℂ × ℂ)

abbrev project : ℂ × ℂ → d.Product := translationProjection d.lattice

def rotation : d.Product → d.Product := translationQuotientMap d.lattice d.rotate_respects

def translation : d.Product → d.Product := translationQuotientMap d.lattice d.shift_respects

theorem commute : Function.Commute d.rotation d.translation := by
  intro t
  obtain ⟨x, rfl⟩ := (show Surjective d.project from Quotient.mk_surjective) t
  exact (translationProjection_eq_iff d.lattice).mpr (d.commute_mod x)

theorem project_transform (k l : ℕ) (x : ℂ × ℂ) :
    d.project (d.transform k l x) = d.rotation^[k] (d.translation^[l] (d.project x)) := by
  rw [d.transform_eq, (d.commute.iterate_iterate k l).eq]
  unfold rotation translation project
  rw [translationQuotientMap_iterate, translationQuotientMap_iterate]

theorem free (k l : ℕ) (t : d.Product) :
    d.rotation^[k] (d.translation^[l] t) = t ↔ n ∣ k ∧ m ∣ l := by
  obtain ⟨x, rfl⟩ := (show Surjective d.project from Quotient.mk_surjective) t
  rw [← d.project_transform, project, translationProjection_eq_iff, d.transform_fixed_iff]

theorem related_iff (x y : ℂ × ℂ) :
    d.Related x y ↔ ∃ k l : ℕ, d.rotation^[k] (d.translation^[l] (d.project x)) = d.project y := by
  simp only [Related, ← d.project_transform, project, translationProjection_eq_iff]

theorem rotation_holomorphic :
    ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ d.rotation :=
  contMDiff_translationQuotientMap _ _ (by unfold rotate; fun_prop)

theorem translation_holomorphic :
    ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ d.translation :=
  contMDiff_translationQuotientMap _ _ (by unfold shift; fun_prop)

theorem volume :
    (1 : d.Product → ℂ) ∈ canonicalPower (ℂ × ℂ) d.Product 1 ∧
    powerPullback (ℂ × ℂ) d.rotation 1 1 = d.c • 1 ∧
    powerPullback (ℂ × ℂ) d.translation 1 1 = 1 := by
  have hp := isLocalDiffeomorph_translationProjection d.lattice
  have hs : Surjective d.project := Quotient.mk_surjective
  have hw : powerPullback (ℂ × ℂ) d.project 1 1 = 1 := by
    funext x
    simp [powerPullback, project, mapJacobian_translationProjection]
  refine ⟨?_, powerPullback_standard_volume hp hs hw d.rotation_holomorphic
    (show ContDiff ℂ ∞ d.rotate by unfold rotate; fun_prop) rfl d.jacobian_rotate, ?_⟩
  · apply mem_canonicalPower_iff.mpr
    intro p
    apply (contMDiffOn_const (c := (1 : ℂ))).congr
    intro x hx
    simp [powerCoeff, transition_translationQuotient d.lattice (mem_chart_source _ x) hx]
  · simpa only [one_smul] using powerPullback_standard_volume hp hs hw d.translation_holomorphic
      (show ContDiff ℂ ∞ d.shift by unfold shift; fun_prop) rfl d.jacobian_shift

end ComplexGeometry.BiellipticData
