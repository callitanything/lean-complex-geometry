module

public import ComplexGeometry.Divisor.Arc.ArcCoefficient
import ComplexGeometry.Curve.Germ.CurveDivisibility

/-!
# Minimal finite order along an arc

Minimize over sections on all smaller tubes about the marked value.
This ensures that the comparison is available on arbitrary subopens
containing that value.
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {L : LineCocycle E M ι}
  {B : Type*} [TopologicalSpace B] {p : M → B}
  {hp : Continuous p} {U V : Opens B} {c : ℂ → M}

/-- The coefficient has finite order and realizes the minimum over
all sections defined near the marked fiber inside this tube. -/
def HasMinimalArcOrder (hp : Continuous p) (s : L.sectionsOn (fiberTube hp U))
    (c : ℂ → M) : Prop :=
  curveOrderAt (L.arcCoeff s c) 0 ≠ ⊤ ∧
    ∀ V : Opens B, V ≤ U → p (c 0) ∈ V → ∀ t : L.sectionsOn (fiberTube hp V),
      curveOrderAt (L.arcCoeff s c) 0 ≤ curveOrderAt (L.arcCoeff t c) 0

theorem exists_minimal_arc_order (hU : p (c 0) ∈ U)
    (s : L.sectionsOn (fiberTube hp U)) (hn : curveOrderAt (L.arcCoeff s c) 0 ≠ ⊤) :
    ∃ V : Opens B, V ≤ U ∧ p (c 0) ∈ V ∧
      ∃ t : L.sectionsOn (fiberTube hp V), HasMinimalArcOrder hp t c := by
  classical
  let P : ℕ → Prop := fun n ↦ ∃ V : Opens B, V ≤ U ∧ p (c 0) ∈ V ∧
    ∃ t : L.sectionsOn (fiberTube hp V), curveOrderAt (L.arcCoeff t c) 0 = n
  obtain ⟨n, hn'⟩ := ENat.ne_top_iff_exists.mp hn
  have hex : ∃ n, P n := ⟨n, U, le_rfl, hU, s, hn'.symm⟩
  obtain ⟨V, hVU, hV, t, ht⟩ := Nat.find_spec hex
  refine ⟨V, hVU, hV, t, ?_, ?_⟩
  · rw [ht]
    exact ENat.natCast_ne_top _
  · intro W hWV hW u
    by_cases htop : curveOrderAt (L.arcCoeff u c) 0 = ⊤
    · rw [htop]
      exact le_top
    · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp htop
      have hkP : P k := ⟨W, hWV.trans hVU, hW, u, hk.symm⟩
      have hmin : Nat.find hex ≤ k := Nat.find_min' hex hkP
      rw [ht, ← hk]
      exact_mod_cast hmin

theorem HasMinimalArcOrder.restrict {s : L.sectionsOn (fiberTube hp U)}
    (h : HasMinimalArcOrder hp s c) (i : V ≤ U) (hV : p (c 0) ∈ V)
    (hc : ContinuousAt c 0) :
    HasMinimalArcOrder hp (L.restrictSections (fiberTube_mono hp i) s) c := by
  have hcV : c 0 ∈ fiberTube hp V := hV
  have he := curveOrderAt_congr (L.arcCoeff_restrict (fiberTube_mono hp i) s hcV hc)
  constructor
  · rw [he]
    exact h.1
  · intro W hWV hW t
    rw [he]
    exact h.2 W (hWV.trans i) hW t

theorem HasMinimalArcOrder.exists_quotient {s : L.sectionsOn (fiberTube hp U)}
    (h : HasMinimalArcOrder hp s c) (hc : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ∞ c 0)
    (hU : p (c 0) ∈ U) (t : L.sectionsOn (fiberTube hp U)) :
    ∃ g : ℂ → ℂ, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ g 0 ∧
      ∀ᶠ z in 𝓝 0, L.arcCoeff t c z = g z * L.arcCoeff s c z := by
  have hcU : c 0 ∈ fiberTube hp U := hU
  exact (curveOrderAt_le_iff (L.contMDiffAt_arcCoeff s hcU hc)
    (L.contMDiffAt_arcCoeff t hcU hc)).mp (h.2 U le_rfl hU t)

end ComplexGeometry.LineCocycle
