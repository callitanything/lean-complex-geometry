module
public import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-! # A bijective local diffeomorphism as a global diffeomorphism -/

public noncomputable section
open Function Filter Set IsManifold
open scoped ContDiff Manifold Topology
namespace ComplexGeometry

/-- A bijective local diffeomorphism has a global inverse and preserves its forward map. -/
theorem exists_diffeomorph_of_bijective_local {𝕜 E F H G A C : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace H] [TopologicalSpace G]
    (I : ModelWithCorners 𝕜 E H) (J : ModelWithCorners 𝕜 F G)
    [TopologicalSpace A] [ChartedSpace H A] [TopologicalSpace C] [ChartedSpace G C]
    {n : WithTop ℕ∞} (q : A → C) (hq : IsLocalDiffeomorph I J n q) (hb : Bijective q) :
    ∃ e : Diffeomorph I J A C n, (e : A → C) = q := by
  let ei : A ≃ C := Equiv.ofBijective q hb
  have hinv : ContMDiff J I n ei.symm := by
    intro y
    let x := ei.symm y
    have hxy : q x = y := ei.apply_symm_apply y
    have hright : (q ∘ (hq x).localInverse) =ᶠ[𝓝 y] id := by
      simpa only [hxy] using (hq x).localInverse_eventuallyEq_right
    have he : ei.symm =ᶠ[𝓝 y] (hq x).localInverse := by
      filter_upwards [hright] with z hz
      apply hb.1
      exact (ei.apply_symm_apply z).trans hz.symm
    have hlocalInv := (hq x).contMDiffAt_localInverse
    rw [hxy] at hlocalInv
    exact hlocalInv.congr_of_eventuallyEq he
  exact ⟨{ toEquiv := ei, contMDiff_toFun := hq.contMDiff, contMDiff_invFun := hinv }, rfl⟩

end ComplexGeometry
