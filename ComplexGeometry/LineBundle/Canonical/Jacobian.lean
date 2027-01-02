module

public import ComplexGeometry.LineBundle.Canonical.Basic
public import ComplexGeometry.LineBundle.Tensor.Iso
public import ComplexGeometry.Manifold.Canonical.Section.PowerDescent

/-!
# The determinant map on the canonical line

For maps of equal model dimension the determinant is a bundle morphism,
including at ramification points. A local biholomorphism gives an
isomorphism and therefore an action on each integral tensor power.
-/

public noncomputable section

open Function Set TopologicalSpace
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y]
  [FiniteDimensional ℂ E] {f : X → Y}

private theorem jacobian_coeff_formula (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ f)
    {x p : X} {q : Y} (hp : x ∈ (chartAt E p).source)
    (hq : f x ∈ (chartAt E q).source) :
    (((canonicalLine E Y).pullback hf).homLine (canonicalLine E X)).coeff
      (fun y ↦ mapJacobian E f y (f y) y) (q, p) x = mapJacobian E f p q x := by
  rw [LineCocycle.homLine_coeff]
  change (transition E x p x * mapJacobian E f x (f x) x) /
    transition E (f x) q (f x) = mapJacobian E f p q x
  have h := powerCoeff_powerPullback hf.contMDiffAt hp hq 1 (fun _ ↦ (1 : ℂ))
  simp only [powerCoeff, powerPullback, zpow_one, mul_one] at h
  exact (div_eq_iff (transition_ne_zero (mem_chart_source E (f x)) hq)).2 h

/-- The determinant of the differential, with values in the Hom line. -/
@[expose] def jacobianHom (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ f) :
    ((canonicalLine E Y).pullback hf).Hom (canonicalLine E X) :=
  ⟨fun x ↦ mapJacobian E f x (f x) x, by
    apply (((canonicalLine E Y).pullback hf).homLine (canonicalLine E X)).mem_sections_iff_at_index.mpr
    intro x
    have h := contMDiffAt_mapJacobian hf.contMDiffAt (mem_chart_source E x) (mem_chart_source E (f x))
    apply h.congr_of_eventuallyEq
    filter_upwards [(chartAt E x).open_source.mem_nhds (mem_chart_source E x),
      hf.continuous.continuousAt.preimage_mem_nhds
        ((chartAt E (f x)).open_source.mem_nhds (mem_chart_source E (f x)))] with y hy hfy
    exact jacobian_coeff_formula hf hy hfy
  ⟩

/-- In source and target charts the Jacobian homomorphism has the corresponding Jacobian coefficient. -/
theorem jacobianHom_coeff (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ f) {x p : X} {q : Y}
    (hp : x ∈ (chartAt E p).source) (hq : f x ∈ (chartAt E q).source) :
    (((canonicalLine E Y).pullback hf).homLine (canonicalLine E X)).coeff
        (jacobianHom hf).val (q, p) x = mapJacobian E f p q x := by
  exact jacobian_coeff_formula hf hp hq

variable (hf : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ f)

/-- For a local biholomorphism `f : X → Y`, the isomorphism from the pullback of `K_Y` to `K_X` given
by the determinant of the differential. In the frames of the preferred charts at `f x` and `x` it
multiplies the coefficient at `x` by the Jacobian determinant, by `jacobianIso_apply`. -/
@[expose] def jacobianIso :
    ((canonicalLine E Y).pullback hf.contMDiff).Iso (canonicalLine E X) where
  hom := jacobianHom hf.contMDiff
  ne_zero := by
    intro x
    exact mapJacobian_ne_zero (hf x) (mem_chart_source E x) (mem_chart_source E (f x))

/-- The multiplier of `jacobianIso` at `x` is the Jacobian determinant of `f` in the preferred charts
at `x` and `f x`. -/
theorem jacobianIso_apply (x : X) :
    (jacobianIso hf).hom.val x = mapJacobian E f x (f x) x := rfl

/-- The isomorphism from the pullback of `K_Y ^ m` to `K_X ^ m`, for any integer `m`. It is the
`m`-th power of `jacobianIso`. -/
@[expose] def jacobianPowerIso (m : ℤ) :
    (((canonicalLine E Y).power m).pullback hf.contMDiff).Iso ((canonicalLine E X).power m) :=
  (jacobianIso hf).power m

/-- The multiplier of the signed-power isomorphism is the corresponding integer power of the Jacobian. -/
theorem jacobianPowerIso_apply (m : ℤ) (x : X) :
    (jacobianPowerIso hf m).hom.val x = mapJacobian E f x (f x) x ^ m := by
  rfl

/-- Pulling back sections by composition followed by the determinant gives
the original action of `powerPullback`, including in negative degrees. -/
theorem jacobianPowerIso_pullbackSections (m : ℤ) (s : canonicalPower E Y m) :
    ((jacobianPowerIso hf m).sectionsEquiv
      (((canonicalLine E Y).power m).pullbackSections hf.contMDiff s)).val =
        powerPullback E f m s.val := by
  rfl

end ComplexGeometry
