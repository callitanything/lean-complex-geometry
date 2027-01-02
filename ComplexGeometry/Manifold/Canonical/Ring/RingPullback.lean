module

public import ComplexGeometry.Manifold.Canonical.Ring.KodairaDimension
import ComplexGeometry.Manifold.Canonical.Section.PowerDescent
import ComplexGeometry.Fibration.RegularValue.CriticalValues
public import ComplexGeometry.Manifold.Canonical.Ring.PowerTransfer
import ComplexGeometry.Manifold.Canonical.Coordinates.PowerBundle
import ComplexGeometry.Manifold.Canonical.Section.PowerHartogs

/-!
# The canonical ring is contravariant in equal dimension

A holomorphic map between manifolds with the same model pulls sections back
in every nonnegative degree, even at ramification points. Algebraically this
is substitution of the Jacobian times the grading variable. Dense image of
the regular points suffices for injectivity.
-/

public noncomputable section

open Function Set Module Polynomial
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {E M N : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
  {φ : M → N}

private def reindex (φ : M → N) : (N → ℂ) →ₐ[ℂ] (M → ℂ) where
  toFun f := f ∘ φ
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

/-- Pull back the preferred coefficient functions and substitute J X for X. -/
private def gradedPullback (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
    (φ : M → N) : Polynomial (N → ℂ) →ₐ[ℂ] Polynomial (M → ℂ) :=
  eval₂AlgHom (CAlgHom.comp (reindex φ)) (C (fun x ↦ mapJacobian E φ x (φ x) x) * X)
    (fun _ ↦ Commute.all _ _)

private theorem coeff_gradedPullback (p : Polynomial (N → ℂ)) (n : ℕ) :
    (gradedPullback E φ p).coeff n = powerPullback E φ n (p.coeff n) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, coeff_add, coeff_add, hp, hq]
    funext x
    exact (mul_add _ _ _).symm
  | monomial i f =>
    rw [gradedPullback, eval₂AlgHom_apply, eval₂_monomial, mul_pow]
    change (C (f ∘ φ) * (C (fun x ↦ mapJacobian E φ x (φ x) x) ^ i * X ^ i)).coeff n = _
    rw [← mul_assoc, ← map_pow, ← map_mul, coeff_C_mul_X_pow, coeff_monomial]
    funext x
    by_cases h : n = i
    · subst n
      simp [powerPullback, mul_comm]
    · simp [h, powerPullback]

variable [FiniteDimensional ℂ E]

theorem powerPullback_mem_nat (hφ : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ φ)
    {n : ℕ} {f : N → ℂ} (hf : f ∈ canonicalPower E N (n : ℤ)) :
    powerPullback E φ n f ∈ canonicalPower E M (n : ℤ) := by
  intro p x hx
  have hq := mem_chart_source E (φ x)
  have hJ := contMDiffAt_mapJacobian hφ.contMDiffAt hx hq
  have hu := (chartAt E (φ x)).open_source.mem_nhds hq
  have hc := (mem_canonicalPower_iff.mp hf (φ x)).contMDiffAt hu
  apply ContMDiffAt.contMDiffWithinAt
  apply ((hJ.pow n).mul (hc.comp x hφ.contMDiffAt)).congr_of_eventuallyEq
  filter_upwards [(chartAt E p).open_source.mem_nhds hx,
    hφ.continuous.continuousAt.preimage_mem_nhds hu] with y hp hq'
  simpa only [zpow_natCast, Pi.mul_apply, comp_apply] using
    powerCoeff_powerPullback hφ.contMDiffAt hp hq' (n : ℤ) f

/-- The linear pullback on one homogeneous component. -/
@[expose] def pluricanonicalPullback (hφ : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ φ) (n : ℕ) :
    canonicalPower E N (n : ℤ) →ₗ[ℂ] canonicalPower E M (n : ℤ) where
  toFun f := ⟨_, powerPullback_mem_nat hφ f.property⟩
  map_add' _ _ := Subtype.ext (funext fun _ ↦ mul_add _ _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ ↦ mul_left_comm _ _ _)

/-- Pullback of the whole canonical ring, preserving degrees. -/
def canonicalRingPullback (hφ : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ φ) :
    canonicalRing E N →ₐ[ℂ] canonicalRing E M :=
  ((gradedPullback E φ).comp (canonicalRing E N).val).codRestrict (canonicalRing E M) <| by
    intro p n
    change (gradedPullback E φ p.val).coeff n ∈ _
    rw [coeff_gradedPullback]
    exact powerPullback_mem_nat hφ (p.property n)

theorem coeff_canonicalRingPullback (hφ : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ φ)
    (p : canonicalRing E N) (n : ℕ) :
    (canonicalRingPullback hφ p).val.coeff n = powerPullback E φ n (p.val.coeff n) :=
  coeff_gradedPullback (E := E) (φ := φ) p.val n

@[simp]
theorem pluricanonicalPullback_val (hφ : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ φ)
    (n : ℕ) (f : canonicalPower E N (n : ℤ)) :
    (pluricanonicalPullback hφ n f).val = powerPullback E φ n f.val :=
  rfl

@[simp]
theorem canonicalRingPullback_term (hφ : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ φ)
    (n : ℕ) (f : canonicalPower E N (n : ℤ)) :
    canonicalRingPullback hφ (canonicalTerm n f) =
      canonicalTerm n (pluricanonicalPullback hφ n f) := by
  apply Subtype.ext
  ext i x
  rw [coeff_canonicalRingPullback, canonicalTerm_val, canonicalTerm_val, coeff_C_mul_X_pow,
    coeff_C_mul_X_pow, pluricanonicalPullback_val]
  split
  · subst i
    rfl
  · simp [powerPullback]

/-- Composition of pullbacks, with no nonvanishing condition on the Jacobians. -/
theorem canonicalRingPullback_comp {P : Type*} [TopologicalSpace P] [ChartedSpace E P]
    [IsManifold 𝓘(ℂ, E) ∞ P] {ψ : N → P}
    (hφ : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ φ) (hψ : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ ψ) :
    canonicalRingPullback (hψ.comp hφ) = (canonicalRingPullback hφ).comp
      (canonicalRingPullback hψ) := by
  apply AlgHom.ext
  intro p
  apply Subtype.ext
  ext i x
  rw [AlgHom.comp_apply, coeff_canonicalRingPullback, coeff_canonicalRingPullback,
    coeff_canonicalRingPullback, powerPullback_comp hφ hψ]

variable (hφ : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ φ)
  (hd : Dense (φ '' {x : M | mapJacobian E φ x (φ x) x ≠ 0}))

include hd in
theorem pluricanonicalPullback_injective_of_dense (n : ℕ) :
    Injective (pluricanonicalPullback hφ n) := by
  intro f g he
  apply canonicalPower_ext_of_dense hd
  rintro y ⟨x, hx, rfl⟩
  have he' := congrArg (fun u : canonicalPower E M (n : ℤ) ↦ u.val x) he
  simp only [pluricanonicalPullback_val, powerPullback] at he'
  exact mul_left_cancel₀ (zpow_ne_zero _ hx) he'

include hd in
theorem canonicalRingPullback_injective_of_dense :
    Injective (canonicalRingPullback hφ) := by
  intro p q he
  apply Subtype.ext
  ext n x
  have he' := congrArg (fun u : canonicalRing E M ↦ u.val.coeff n) he
  simp only [coeff_canonicalRingPullback] at he'
  have h := pluricanonicalPullback_injective_of_dense hφ hd n
    (a₁ := ⟨_, p.property n⟩) (a₂ := ⟨_, q.property n⟩) (Subtype.ext he')
  exact congrFun (congrArg Subtype.val h) x

omit [FiniteDimensional ℂ E] in
theorem powerPullback_id (m : ℤ) (f : M → ℂ) :
    powerPullback E id m f = f := by
  funext x
  simp [powerPullback, mapJacobian_local_id (E := E) (u := @id M) (y := x) Filter.EventuallyEq.rfl]

@[simp]
theorem canonicalRingPullback_id :
    canonicalRingPullback (contMDiff_id (I := 𝓘(ℂ, E)) (M := M)) =
      AlgHom.id ℂ (canonicalRing E M) := by
  apply AlgHom.ext
  intro p
  apply Subtype.ext
  ext n
  rw [coeff_canonicalRingPullback, powerPullback_id]
  rfl

variable [CompactSpace M] (hs : Surjective φ)

include hs in
theorem pluricanonicalPullback_injective (n : ℕ) :
    Injective (pluricanonicalPullback hφ n) :=
  pluricanonicalPullback_injective_of_dense hφ (dense_image_regularPoints hφ hs) n

include hs in
theorem canonicalRingPullback_injective :
    Injective (canonicalRingPullback hφ) :=
  canonicalRingPullback_injective_of_dense hφ (dense_image_regularPoints hφ hs)

include hφ hs in
theorem plurigenus_le_of_surjective [T2Space M] (n : ℕ) :
    plurigenus E N n ≤ plurigenus E M n := by
  have := finiteDimensional_canonicalPower E M (n : ℤ)
  exact LinearMap.finrank_le_finrank_of_injective (pluricanonicalPullback_injective hφ hs n)

include hφ hs in
/-- The surjective-map inequality of Compact Complex Surfaces, I.7.4. -/
theorem kodairaDimension_le_of_surjective :
    kodairaDimension E N ≤ kodairaDimension E M :=
  kodairaDimension_le_of_injective E N _ (canonicalRingPullback_injective hφ hs)

end ComplexGeometry
