module

import ComplexGeometry.Manifold.Canonical.Section.PowerDescent
import ComplexGeometry.Manifold.Canonical.Ring.Torsion
public import ComplexGeometry.Manifold.Canonical.Ring.PowerTransfer

/-!
# The character of a group acting on a holomorphic volume form

A local biholomorphism of a compact connected complex manifold takes a
volume form to a nonzero constant multiple of itself. Pullback reverses
composition, but the scalars commute. The resulting character is intrinsic.
-/

@[expose] public noncomputable section

open Function
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [CompactSpace X] [ConnectedSpace X] {w : X → ℂ}
  (hw : w ∈ canonicalPower E X 1) (h₀ : ∀ x, w x ≠ 0)

include hw h₀ in
theorem existsUnique_volume_multiplier {a : X → X}
    (ha : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ a) :
    ∃! c : ℂˣ, powerPullback E a 1 w = (c : ℂ) • w := by
  obtain ⟨c, hc⟩ := proportional_to_frame (powerPullback_mem ha hw) hw h₀
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  have h : c ≠ 0 := by
    intro hz
    have he : c * w x = mapJacobian E a x (a x) x ^ (1 : ℤ) * w (a x) := congrFun hc x
    rw [hz, zero_mul, zpow_one] at he
    exact mul_ne_zero (mapJacobian_ne_zero (ha x) (mem_chart_source E x)
      (mem_chart_source E (a x))) (h₀ _) he.symm
  refine ⟨Units.mk0 c h, hc.symm, fun d hd ↦ Units.ext ?_⟩
  exact mul_right_cancel₀ (h₀ x) (congrFun (hd.symm.trans hc.symm) x)

/-- The unique multiplier for a single map. -/
def volumeMultiplier {a : X → X} (hw : w ∈ canonicalPower E X 1) (h₀ : ∀ x, w x ≠ 0)
    (ha : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ a) : ℂˣ :=
  (existsUnique_volume_multiplier hw h₀ ha).choose

theorem powerPullback_volumeMultiplier {a : X → X}
    (ha : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ a) :
    powerPullback E a 1 w = (volumeMultiplier hw h₀ ha : ℂ) • w :=
  (existsUnique_volume_multiplier hw h₀ ha).choose_spec.1

variable {G : Type*} [Group G] [MulAction G X]
  (ha : ∀ g : G, IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (fun x : X ↦ g • x))

/-- The scalar of pullback, with values in the multiplicative group of the complex line. -/
def volumeCharacter (hw : w ∈ canonicalPower E X 1) (h₀ : ∀ x, w x ≠ 0)
    (ha : ∀ g : G, IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (fun x : X ↦ g • x)) :
    G →* ℂˣ where
  toFun g := volumeMultiplier hw h₀ (ha g)
  map_one' := by
    apply (existsUnique_volume_multiplier hw h₀ (ha 1)).unique
      (powerPullback_volumeMultiplier hw h₀ (ha 1))
    rw [show (fun x : X ↦ (1 : G) • x) = id from funext (one_smul G)]
    funext x
    simp only [powerPullback, id_eq, mapJacobian_local_id (Filter.EventuallyEq.refl _ _),
      zpow_one, Pi.smul_apply, smul_eq_mul, Units.val_one]
  map_mul' g k := by
    apply (existsUnique_volume_multiplier hw h₀ (ha (g * k))).unique
      (powerPullback_volumeMultiplier hw h₀ (ha (g * k)))
    have hcomp : (fun x : X ↦ (g * k) • x) =
        (fun x : X ↦ g • x) ∘ (fun x : X ↦ k • x) := funext (mul_smul g k)
    rw [hcomp, powerPullback_comp (ha k).contMDiff (ha g).contMDiff,
      powerPullback_volumeMultiplier hw h₀ (ha g)]
    funext x
    have he := congrFun (powerPullback_volumeMultiplier hw h₀ (ha k)) x
    simp only [powerPullback, Pi.smul_apply, smul_eq_mul, Units.val_mul] at he ⊢
    rw [mul_left_comm, he, mul_assoc]

theorem powerPullback_eq_volumeCharacter (g : G) :
    powerPullback E (fun x : X ↦ g • x) 1 w = (volumeCharacter hw h₀ ha g : ℂ) • w :=
  powerPullback_volumeMultiplier hw h₀ (ha g)


theorem volumeCharacter_eq {v : X → ℂ} (hv : v ∈ canonicalPower E X 1)
    (hv₀ : ∀ x, v x ≠ 0) : volumeCharacter hw h₀ ha = volumeCharacter hv hv₀ ha := by
  obtain ⟨a, he⟩ := proportional_to_frame hv hw h₀
  apply MonoidHom.ext
  intro g
  refine (existsUnique_volume_multiplier hv hv₀ (ha g)).unique ?_
    (powerPullback_eq_volumeCharacter hv hv₀ ha g)
  conv_lhs => rw [← he]
  have hsmul : powerPullback E (fun x : X ↦ g • x) 1 (a • w) =
      a • powerPullback E (fun x : X ↦ g • x) 1 w := by
    funext x
    simp only [powerPullback, Pi.smul_apply, smul_eq_mul, mul_left_comm a]
  rw [hsmul, powerPullback_eq_volumeCharacter hw h₀ ha, smul_comm a, he]

theorem powerPullback_zpow_volume (g : G) (m : ℤ) :
    powerPullback E (fun x : X ↦ g • x) m (w ^ m) =
      ((volumeCharacter hw h₀ ha g : ℂ) ^ m) • (w ^ m) := by
  funext x
  have he := congrFun (powerPullback_eq_volumeCharacter hw h₀ ha g) x
  simp only [powerPullback, Pi.smul_apply, smul_eq_mul, zpow_one] at he
  simp only [powerPullback, Pi.pow_apply, Pi.smul_apply, smul_eq_mul, ← mul_zpow, he]

theorem volume_invariant_iff (m : ℤ) :
    (∀ g : G, powerPullback E (fun x : X ↦ g • x) m (w ^ m) = w ^ m) ↔
      volumeCharacter hw h₀ ha ^ m = 1 := by
  constructor
  · intro h
    apply MonoidHom.ext
    intro g
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    have he := congrFun ((powerPullback_zpow_volume hw h₀ ha g m).symm.trans (h g)) x
    rw [MonoidHom.zpow_apply, MonoidHom.one_apply, ← Units.val_eq_one, Units.val_zpow_eq_zpow_val]
    exact mul_right_cancel₀ (zpow_ne_zero m (h₀ x)) (he.trans (one_mul _).symm)
  · intro h g
    have he := DFunLike.congr_fun h g
    rw [MonoidHom.zpow_apply, MonoidHom.one_apply] at he
    rw [powerPullback_zpow_volume hw h₀ ha g m, ← Units.val_zpow_eq_zpow_val,
      he, Units.val_one, one_smul]

end ComplexGeometry
