module

public import ComplexGeometry.Manifold.Meromorphic.SheetGerm
public import ComplexGeometry.Manifold.Canonical.Descent.CoverNorm

/-!
# Local algebras of families of meromorphic germs
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.meromorphicFunctions

open MeromorphicFunction

variable {E M N : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ,E) ∞ N] {p : M → N}
  {d : ℕ}

variable (E) in
/-- Families representable by one fraction on a neighbourhood of the given
point. No condition is imposed on the other germs of the family. -/
def representedNear (y : N) : Subalgebra ℂ (∀ z : N, meromorphicGerms E z) where
  carrier := {v | ∃ f g : N → ℂ, ∀ᶠ z in 𝓝 y, RepresentsAt E v f g z}
  add_mem' := by
    rintro _ _ ⟨f,g,h⟩ ⟨a,b,k⟩
    exact ⟨_, _, (h.and k).mono fun _ hz ↦ hz.1.add hz.2⟩
  mul_mem' := by
    rintro _ _ ⟨f,g,h⟩ ⟨a,b,k⟩
    exact ⟨_, _, (h.and k).mono fun _ hz ↦ hz.1.mul hz.2⟩
  algebraMap_mem' c := ⟨_, _, Eventually.of_forall (representsAt_const c)⟩

theorem mem_iff_representedNear {v : ∀ z : N, meromorphicGerms E z} :
    v ∈ meromorphicFunctions E N ↔ ∀ y : N, v ∈ representedNear E y := Iff.rfl

/-- A simultaneous enumeration that works at one specified point can be
completed arbitrarily away from its neighbourhood. -/
theorem exists_representedNear_sheetGerm (hp : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ p)
    (hs : HasLocalSheets E p d) (u : meromorphicFunctions E M) (y : N) :
    ∃ e : ∀ z, Fin d ≃ {x : M // p x = z}, ∀ i,
      (fun z ↦ sheetGerm hp u (e z i)) ∈ representedNear E y := by
  classical
  obtain ⟨U, σ, ho, hy, hσ, he⟩ := hs y
  let e (z : N) := if hz : z ∈ U then (he z hz).choose else hs.sheets z
  have hs' (z : N) (hz : z ∈ U) (i : Fin d) : (e z i).val = σ i z := by
    simp only [e, dite_eq_left hz]
    exact (he z hz).choose_spec i
  refine ⟨e, fun i ↦ ?_⟩
  obtain ⟨f,g,hfg⟩ := exists_representatives u (σ i y)
  refine ⟨f ∘ σ i, g ∘ σ i, ?_⟩
  filter_upwards [ho.mem_nhds hy,
    (hσ i ⟨y, hy⟩).contMDiffAt.continuousAt.tendsto.eventually hfg] with z hz hz'
  refine representsAt_sheetGerm hp u (hs' z hz i) rfl (hσ i ⟨z, hz⟩).contMDiffAt ?_ hz'
  filter_upwards [ho.mem_nhds hz] with w hw
  change p (σ i w) = w
  rw [← hs' w hw i]
  exact (e w i).property

end ComplexGeometry.meromorphicFunctions
