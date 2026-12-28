module

public import ComplexGeometry.Manifold.Open.OpenRestriction
public import ComplexGeometry.Manifold.Canonical.Section.PowerDescent

/-!
# Restriction of integral canonical powers

An open subset inherits the preferred chart at each of its points.
Consequently the pullback along inclusion simply restricts the stored values,
even though these values in point-dependent frames need not be continuous.
-/

@[expose] public noncomputable section

open Function Set TopologicalSpace
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {E M N : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
  {U V W : Opens M} {m : ℤ}

theorem mapJacobian_subtypeVal (x : U) :
    mapJacobian E (Subtype.val : U → M) x x.val x = 1 := by
  have he := Opens.chartAt_subtypeVal_symm_eventuallyEq (H := E) U (x := x)
  have he' := he.fun_comp (chartAt E x.val)
  have hid := mapJacobian_local_id (E := E) (u := id) (y := x.val) Filter.EventuallyEq.rfl
  unfold mapJacobian jacobian at hid ⊢
  have hx : chartAt E x x = chartAt E x.val x.val := rfl
  rw [hx, ← he'.fderiv_eq]
  exact hid

theorem mapJacobian_inclusion (h : U ≤ V) (x : U) :
    mapJacobian E (Opens.inclusion h) x (Opens.inclusion h x) x = 1 := by
  have he := Opens.chartAt_inclusion_symm_eventuallyEq (H := E) h (x := x)
  have he' := he.fun_comp (chartAt E (Opens.inclusion h x))
  have hid := mapJacobian_local_id (E := E) (u := id) (y := Opens.inclusion h x) Filter.EventuallyEq.rfl
  unfold mapJacobian jacobian at hid ⊢
  have hx : chartAt E x x = chartAt E (Opens.inclusion h x) (Opens.inclusion h x) := rfl
  rw [hx, ← he'.fderiv_eq]
  exact hid

theorem powerPullback_subtypeVal (U : Opens M) (m : ℤ) (s : M → ℂ) :
    powerPullback E (Subtype.val : U → M) m s = s ∘ Subtype.val := by
  funext x
  simp [powerPullback, mapJacobian_subtypeVal]

theorem powerPullback_inclusion (h : U ≤ V) (m : ℤ) (s : V → ℂ) :
    powerPullback E (Opens.inclusion h) m s = s ∘ Opens.inclusion h := by
  funext x
  simp [powerPullback, mapJacobian_inclusion]

/-- Pullback commutes with simultaneous restriction in source and target. -/
theorem powerPullback_openRestrict {π : M → N} (hπ : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ π)
    {T : Opens N} (h : MapsTo π (U : Set M) (T : Set N)) (m : ℤ) (s : N → ℂ) :
    powerPullback E (fun x : U ↦ (⟨π x, h x.2⟩ : T)) m (s ∘ Subtype.val) =
      (powerPullback E π m s) ∘ Subtype.val := by
  have hr : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (fun x : U ↦ (⟨π x, h x.2⟩ : T)) :=
    (ContMDiff.subtypeVal_comp_iff T _).mp (hπ.comp contMDiff_subtypeVal)
  have ha := powerPullback_comp hr (contMDiff_subtypeVal (U := T)) m s
  have hb := powerPullback_comp (contMDiff_subtypeVal (U := U)) hπ m s
  rw [powerPullback_subtypeVal] at ha hb
  exact ha.symm.trans hb

variable [FiniteDimensional ℂ E]

/-- Signed pullback is linear for local biholomorphisms. -/
def powerPullbackLinear {π : M → N} (hπ : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ π)
    (m : ℤ) : canonicalPower E N m →ₗ[ℂ] canonicalPower E M m where
  toFun s := ⟨powerPullback E π m s.val, powerPullback_mem hπ s.property⟩
  map_add' := by
    intro a b
    ext x
    simp [powerPullback, mul_add]
  map_smul' := by
    intro a b
    ext x
    simp [powerPullback, mul_left_comm]

/-- Restriction from the whole manifold. -/
def canonicalPowerToOpen (U : Opens M) (m : ℤ) :
    canonicalPower E M m →ₗ[ℂ] canonicalPower E U m where
  toFun s := ⟨s.val ∘ Subtype.val, by
      simpa [powerPullback_subtypeVal] using
      (powerPullback_mem (isLocalDiffeomorph_subtypeVal U) s.property)
  ⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Restriction between open subsets of the same manifold. -/
def canonicalPowerRestrict (h : U ≤ V) (m : ℤ) :
    canonicalPower E V m →ₗ[ℂ] canonicalPower E U m where
  toFun s := ⟨s.val ∘ Opens.inclusion h, by
      simpa [powerPullback_inclusion] using
      (powerPullback_mem (isLocalDiffeomorph_inclusion h) s.property)
  ⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem canonicalPowerToOpen_apply (s : canonicalPower E M m) (x : U) :
    (canonicalPowerToOpen U m s).val x = s.val x := by
  rfl

@[simp]
theorem canonicalPowerRestrict_apply (h : U ≤ V) (s : canonicalPower E V m) (x : U) :
    (canonicalPowerRestrict h m s).val x = s.val (Opens.inclusion h x) := by
  rfl

@[simp]
theorem canonicalPowerRestrict_refl (s : canonicalPower E U m) :
    canonicalPowerRestrict le_rfl m s = s := by
  rfl

@[simp]
theorem canonicalPowerRestrict_trans (h : U ≤ V) (k : V ≤ W) (s : canonicalPower E W m) :
    canonicalPowerRestrict h m (canonicalPowerRestrict k m s) =
      canonicalPowerRestrict (h.trans k) m s := by
  rfl

@[simp]
theorem canonicalPowerRestrict_toOpen (h : U ≤ V) (s : canonicalPower E M m) :
    canonicalPowerRestrict h m (canonicalPowerToOpen V m s) = canonicalPowerToOpen U m s := by
  rfl

theorem powerPullbackLinear_toOpen {π : M → N}
    (hπ : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ π)
    {T : Opens N} (h : MapsTo π (U : Set M) (T : Set N)) (s : canonicalPower E N m) :
    powerPullbackLinear (isLocalDiffeomorph_openRestrict hπ h) m (canonicalPowerToOpen T m s) =
      canonicalPowerToOpen U m (powerPullbackLinear hπ m s) := by
  apply Subtype.ext
  exact powerPullback_openRestrict hπ.contMDiff h m s.val

end ComplexGeometry
