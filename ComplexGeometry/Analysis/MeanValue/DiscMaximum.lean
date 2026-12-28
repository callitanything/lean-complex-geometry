module

public import ComplexGeometry.Analysis.MeanValue.MeanRigidity
public import ComplexGeometry.Analysis.MeanValue.DiscKernel

/-!
# Rigidity of a fixed difference under disc averaging
-/

public section

open Function MeasureTheory

namespace ComplexGeometry.DiscKernel

variable {r : ℝ} (K : DiscKernel r)

theorem constant_of_compact_range {f : ℂ → ℂ} (hf : Continuous f)
    (hK : IsCompact (Set.range f)) {c : ℂ} (hc : ∀ z, f z - K.average f z = c) :
    ∀ z, f z = f 0 := by
  have he (L : ℂ →L[ℝ] ℝ) : ∃ a b, ∀ z, L (f a) ≤ L (f z) ∧ L (f z) ≤ L (f b) := by
    obtain ⟨_, ⟨a, rfl⟩, ha⟩ :=
      hK.exists_isMinOn (Set.range_nonempty _) L.continuous.continuousOn
    obtain ⟨_, ⟨b, rfl⟩, hb⟩ :=
      hK.exists_isMaxOn (Set.range_nonempty _) L.continuous.continuousOn
    exact ⟨a, b, fun z ↦ ⟨ha (Set.mem_range_self _), hb (Set.mem_range_self _)⟩⟩
  have h (L : ℂ →L[ℝ] ℝ) (z : ℂ) : L (f z) = L (f 0) := by
    apply constant_of_mean_difference K.weight K.positive K.continuous K.supp K.nonneg K.mass
      (L ∘ f) (L.continuous.comp hf) (he L) (L c) _ z
    intro x
    simpa only [map_sub, average, ← L.integral_comp_comm (K.integrable hf x), map_smul,
      smul_eq_mul, comp_apply] using congrArg L (hc x)
  exact fun z ↦ Complex.ext (h Complex.reCLM z) (h Complex.imCLM z)

end ComplexGeometry.DiscKernel
