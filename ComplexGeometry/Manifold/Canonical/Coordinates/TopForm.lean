module

public import ComplexGeometry.Manifold.Canonical.Section.Power
public import ComplexGeometry.Manifold.Canonical.Coordinates.Basic

/-!
# From top forms to canonical coefficients and back

Degree one of the atlas description agrees with genuine holomorphic sections of the
top alternating cotangent bundle. The identification depends on the chosen basis,
and takes a zero in the fiber to a zero of the coefficient at that same point.
-/

@[expose] public noncomputable section

open Bundle Module Set TauCeti
open scoped Manifold ContDiff

namespace ComplexGeometry.CanonicalSection

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  (b : Basis (Fin (finrank ℂ E)) ℂ E)

/-- Evaluate at each point in the frame of its own chart. -/
def coordinates (b : Basis (Fin (finrank ℂ E)) ℂ E) :
    CanonicalSection E M ≃ₗ[ℂ] canonicalPower E M 1 := by
  let forward (s : CanonicalSection E M) : canonicalPower E M 1 :=
    ⟨fun x ↦ coeff b s x x, by
      intro p
      apply (contMDiffOn_coeff b s p).congr
      intro x hx
      simpa [powerCoeff, transition] using
        (coeff_change b s x p (mem_chart_source E x) hx).symm⟩
  let backward (f : canonicalPower E M 1) : CanonicalSection E M :=
    ⟨fun x ↦ f.val x • CanonicalBundle.coordForm 𝓘(ℂ, E) x b x, by
      intro p
      have hlocal : ContMDiffOn 𝓘(ℂ, E) (𝓘(ℂ, E).prod 𝓘(ℂ, TopForm E)) ∞
          (fun x ↦ TotalSpace.mk' (TopForm E) x
            (powerCoeff E 1 f.val p x • CanonicalBundle.coordForm 𝓘(ℂ, E) p b x))
          (chartAt E p).source :=
        (f.property p).smul_section (CanonicalBundle.contMDiffOn_coordForm p b)
      apply (hlocal p (mem_chart_source E p)).contMDiffAt
        ((chartAt E p).open_source.mem_nhds (mem_chart_source E p)) |>.congr_of_eventuallyEq
      filter_upwards [(chartAt E p).open_source.mem_nhds (mem_chart_source E p)] with x hx
      congr 1
      rw [CanonicalBundle.coordForm_eq_det_smul_coordForm (x₀ := x) (x₁ := p) (mem_chart_source E x) hx]
      simp [powerCoeff, transition, smul_smul, mul_comm]⟩
  refine { toFun := forward
           invFun := backward
           left_inv := ?_
           right_inv := ?_
           map_add' := ?_
           map_smul' := ?_ }
  · intro s t
    ext x
    change coeff b (s + t) x x = coeff b s x x + coeff b t x x
    simp [coeff, FiberBundle.trivializationAt_continuousAlternatingMap_apply_snd]
  · intro c s
    ext x
    change coeff b (c • s) x x = c * coeff b s x x
    simp [coeff, FiberBundle.trivializationAt_continuousAlternatingMap_apply_snd]
  · intro s
    apply ContMDiffSection.ext
    intro x
    exact (eq_coeff_smul b s x (mem_chart_source E x)).symm
  · intro f
    ext x
    change (trivializationAt (TopForm E) (CanonicalBundle 𝓘(ℂ, E) M) x
      ⟨x, f.val x • CanonicalBundle.coordForm 𝓘(ℂ, E) x b x⟩).2 b = f.val x
    rw [CanonicalBundle.trivializationAt_apply_snd_smul_coordForm (mem_chart_source E x)]
    simp [b.det_self]

/-- The value of the identification in the forward direction. -/
theorem coordinates_apply (s : CanonicalSection E M) (x : M) :
    (coordinates b s : M → ℂ) x = coeff b s x x := by
  rfl

/-- The inverse assembles the given coefficient times the local volume form. -/
theorem coordinates_symm_apply (f : canonicalPower E M 1) (x : M) :
    (coordinates b).symm f x =
      f.val x • CanonicalBundle.coordForm 𝓘(ℂ, E) x b x := by
  rfl

/-- The identification preserves the zero set. -/
theorem coordinates_eq_zero_iff (s : CanonicalSection E M) (x : M) :
    (coordinates b s : M → ℂ) x = 0 ↔ s x = 0 := by
  exact coeff_eq_zero_iff b s x (mem_chart_source E x)

end ComplexGeometry.CanonicalSection
