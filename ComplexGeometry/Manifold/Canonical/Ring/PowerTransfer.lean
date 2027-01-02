module

public import ComplexGeometry.Manifold.Derivative.MapJacobian
public import ComplexGeometry.Manifold.Canonical.Section.PowerHartogs
public import ComplexGeometry.Manifold.Extension.Hartogs
public import ComplexGeometry.Manifold.Canonical.Coordinates.PowerBundle

/-!
# Pullback followed by Hartogs extension

Suppose a map from the complement of a closed set in one manifold to another is
locally biholomorphic with dense image. If the removed set admits codimension-two
charts, all integer powers of the canonical bundle on the target inject linearly
into the corresponding spaces of sections on the source. The values of the map
at the removed points are arbitrary.
-/

@[expose] public noncomputable section

open Function Module Set
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]

/-- The value in the preferred frame of the pullback in degree m. -/
def powerPullback (φ : M → N) (m : ℤ) (f : N → ℂ) (x : M) : ℂ :=
  mapJacobian E φ x (φ x) x ^ m * f (φ x)

variable {E} {φ : M → N} {p x : M} {q : N} {S : Set M}

theorem powerCoeff_powerPullback
    (hφ : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ φ x)
    (hp : x ∈ (chartAt E p).source) (hq : φ x ∈ (chartAt E q).source)
    (m : ℤ) (f : N → ℂ) :
    powerCoeff E m (powerPullback E φ m f) p x =
      mapJacobian E φ p q x ^ m * powerCoeff E m f q (φ x) := by
  calc
    _ = mapJacobian E φ p (φ x) x ^ m * f (φ x) := by
      rw [powerCoeff, powerPullback,
        mapJacobian_change_source hφ hp (mem_chart_source E x) (mem_chart_source E (φ x)),
        mul_zpow]
      ac_rfl
    _ = _ := by
      rw [powerCoeff, mapJacobian_change_target hφ hp (mem_chart_source E (φ x)) hq, mul_zpow]
      ac_rfl

variable [FiniteDimensional ℂ E]

/-- In fixed coordinates the pullback is holomorphic wherever the map is locally
biholomorphic, also in negative degrees. -/
theorem contMDiffOn_powerPullback (hS : IsOpen S)
    (hφ : IsLocalDiffeomorphOn 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ φ S)
    {m : ℤ} (f : canonicalPower E N m) (p : M) :
    ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ (powerCoeff E m (powerPullback E φ m f.val) p)
      ((chartAt E p).source ∩ S) := by
  intro x hx
  have h := hφ ⟨x, hx.2⟩
  have ht : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ φ x := h.contMDiffAt
  have hq := mem_chart_source E (φ x)
  have hJ := contMDiffAt_mapJacobian ht hx.1 hq
  have hJpow : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ (fun y ↦ mapJacobian E φ p (φ x) y ^ m) x := by
    cases m with
    | ofNat n => simpa using hJ.pow n
    | negSucc n =>
      simpa [zpow_negSucc] using
        (hJ.pow (n + 1)).inv₀ (pow_ne_zero _ (mapJacobian_ne_zero h hx.1 hq))
  have hf := (f.property (φ x)).contMDiffAt ((chartAt E (φ x)).open_source.mem_nhds hq)
  apply ContMDiffAt.contMDiffWithinAt
  apply (hJpow.mul (hf.comp x ht)).congr_of_eventuallyEq
  filter_upwards [(chartAt E p).open_source.mem_nhds hx.1, hS.mem_nhds hx.2,
    ht.continuousAt.preimage_mem_nhds ((chartAt E (φ x)).open_source.mem_nhds hq)] with y hp hy hq'
  exact powerCoeff_powerPullback (hφ ⟨y, hy⟩).contMDiffAt hp hq' m f.val

namespace HasCodimTwoCharts

variable (h : HasCodimTwoCharts E S) (hS : IsClosed S)
  (hφ : IsLocalDiffeomorphOn 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ φ Sᶜ) (m : ℤ)

include h hS hφ in
/-- Extend the pullback of a holomorphic section across the removed subset. -/
theorem existsUnique_extension_of_pullback (f : canonicalPower E N m) :
    ∃! g : canonicalPower E M m, EqOn g.val (powerPullback E φ m f.val) Sᶜ :=
  h.existsUnique_power_extension hS (contMDiffOn_powerPullback hS.isOpen_compl hφ f)

/-- Pullback on the complement followed by the unique extension is complex linear. -/
def transfer : canonicalPower E N m →ₗ[ℂ] canonicalPower E M m := by
  let T (f : canonicalPower E N m) :=
    (h.existsUnique_extension_of_pullback hS hφ m f).exists.choose
  have he (f : canonicalPower E N m) : EqOn (T f).val (powerPullback E φ m f.val) Sᶜ :=
    (h.existsUnique_extension_of_pullback hS hφ m f).exists.choose_spec
  refine { toFun := T, map_add' := ?_, map_smul' := ?_ }
  · intro f g
    apply canonicalPower_ext_of_dense h.dense_compl
    intro x hx
    change (T (f + g)).val x = (T f).val x + (T g).val x
    rw [he (f + g) hx, he f hx, he g hx]
    exact mul_add _ _ _
  · intro c f
    apply canonicalPower_ext_of_dense h.dense_compl
    intro x hx
    change (T (c • f)).val x = c * (T f).val x
    rw [he (c • f) hx, he f hx]
    exact mul_left_comm _ _ _

theorem transfer_apply_off (f : canonicalPower E N m) (hx : x ∈ Sᶜ) :
    (h.transfer hS hφ m f).val x = mapJacobian E φ x (φ x) x ^ m * f.val (φ x) :=
  (h.existsUnique_extension_of_pullback hS hφ m f).exists.choose_spec hx

/-- A dense image gives an injection on sections in every integer degree. -/
theorem transfer_injective (hd : Dense (φ '' Sᶜ)) :
    Injective (h.transfer hS hφ m) := by
  intro f g hfg
  apply canonicalPower_ext_of_dense hd
  rintro _ ⟨x, hx, rfl⟩
  have he := congrArg (fun v : canonicalPower E M m ↦ v.val x) hfg
  rw [h.transfer_apply_off hS hφ m f hx, h.transfer_apply_off hS hφ m g hx] at he
  exact mul_left_cancel₀ (zpow_ne_zero m (mapJacobian_ne_zero (hφ ⟨x, hx⟩)
    (mem_chart_source E x) (mem_chart_source E (φ x)))) he

end HasCodimTwoCharts

end ComplexGeometry
