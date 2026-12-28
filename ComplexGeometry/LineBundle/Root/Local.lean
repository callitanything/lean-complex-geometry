module

public import ComplexGeometry.LineBundle.Root.Basic
public import ComplexGeometry.LineBundle.Section.Trivial
public import ComplexGeometry.Manifold.Covering.Lift.LiftAtlas
public import ComplexGeometry.Topology.Map.LocalHomeomorphism.LocalPullback
import ComplexGeometry.Manifold.Extension.RootRegularity
import Mathlib.Analysis.Complex.CoveringMap

/-!
# Unramified root spaces and the tautological frame
-/

@[expose] public noncomputable section

open Bundle Function Set TopologicalSpace
open scoped Manifold ContDiff Topology

namespace ComplexGeometry.LineCocycle.Root

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {n : ℕ}
  {s : (L.power n).sections} {hn : 0 < n} {hs : ∀ x, s.val x ≠ 0}

theorem isLocalHomeomorph_base : IsLocalHomeomorph (base (s := s) (hn := hn) (hs := hs)) := by
  intro r
  let i := L.indexAt r.base
  apply exists_localHomeomorph_of_pullback (a := coord i) (q := fun z : ℂ ↦ z ^ n)
    (g := (L.power n).coeff s.val i) (U := L.domain i) (L.domain i).isOpen (L.mem_domain r.base)
    continuous_base
  · intro r hr
    exact continuousAt_coord hr
  · intro b y hb hp ha
    exact (continuousAt_iff hb).mpr ⟨hp, ha⟩
  · exact (s.property i).continuousOn
  · intro r hr
    exact coord_pow i r
  · intro y hy z hz
    exact existsUnique_coord hy z hz
  · exact (isCoveringMapOn_npow (𝕜 := ℂ) n (by exact_mod_cast hn.ne')).isLocalHomeomorphOn
      (coord i r) (pow_ne_zero _ (coord_ne_zero r (L.mem_domain r.base)))

instance instChartedSpace : ChartedSpace E (L.Root s hn hs) :=
  liftAtlas E isLocalHomeomorph_base

variable [IsManifold 𝓘(ℂ, E) ∞ M]

instance instIsManifold : IsManifold 𝓘(ℂ, E) ∞ (L.Root s hn hs) :=
  isManifold_liftAtlas isLocalHomeomorph_base

theorem isLocalDiffeomorph_base :
    IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (base (s := s) (hn := hn) (hs := hs)) := by
  exact isLocalDiffeomorph_liftAtlas isLocalHomeomorph_base

theorem contMDiffAt_coord {r : L.Root s hn hs} {i : ι} (hi : r.base ∈ L.domain i) :
    ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ (coord i) r := by
  apply contMDiffAt_of_pow hn (continuousAt_coord hi) (coord_ne_zero r hi)
  simp_rw [coord_pow]
  exact ((s.property i).contMDiffAt ((L.domain i).isOpen.mem_nhds hi)).comp r
    (isLocalDiffeomorph_base r).contMDiffAt

/-- The tautological section of the pullback of `L`. -/
def tautological :
    (L.pullback (isLocalDiffeomorph_base (s := s) (hn := hn) (hs := hs)).contMDiff).sections :=
  ⟨value, by
    apply (L.pullback (isLocalDiffeomorph_base (s := s) (hn := hn) (hs := hs)).contMDiff).mem_sections_iff_at_index.mpr
    intro r
    change ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ (coord (L.indexAt r.base)) r
    exact contMDiffAt_coord (L.mem_domain r.base)
  ⟩

@[simp]
theorem tautological_apply (r : L.Root s hn hs) :
    (tautological (s := s) (hn := hn) (hs := hs)).val r = r.value := by
  rfl

theorem isTrivial_pullback : (L.pullback (isLocalDiffeomorph_base (s := s) (hn := hn) (hs := hs)).contMDiff).IsTrivial := by
  exact ⟨tautological, value_ne_zero⟩

end ComplexGeometry.LineCocycle.Root
