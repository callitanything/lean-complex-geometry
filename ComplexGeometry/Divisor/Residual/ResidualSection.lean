module

public import ComplexGeometry.LineBundle.Section.ScalarSection
import ComplexGeometry.Divisor.Weight.WholeFiber
public import ComplexGeometry.Divisor.Weight.WeightedOrder
public import ComplexGeometry.Fibration.Evaluation.Ratio.FiberFloor

/-!
# Removing all whole fibers from a vertical section

A residual section need not restrict nontrivially to the reduced
fiber. It may still vanish on every component.
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {u v : L.sections} {T H : HolomorphicFunction E M}

/-- Supported on the zero set of the scalar function, with no further
copy of the entire scalar divisor to remove. -/
structure IsResidual (T : HolomorphicFunction E M) (u : L.sections) : Prop where
  bounded : ∃ n : ℕ, DividesSection u (scalarSection (T ^ n))
  maximal : ¬ DividesSection (scalarSection T) u

theorem IsResidual.dense (h : IsResidual T u) (hd : Dense {x | T x ≠ 0}) :
    Dense {x | u.val x ≠ 0} := by
  obtain ⟨n, hn⟩ := h.bounded
  apply hn.dense_of_scalar
  apply hd.mono
  intro x hx
  exact pow_ne_zero n hx

theorem existsUnique_residual (hd : Dense {x | T x ≠ 0})
    (hu : ∃ n : ℕ, DividesSection u (scalarSection (T ^ n))) {r : ℕ}
    (hr : DividesSection (scalarSection (T ^ r)) u)
    (hr' : ¬ DividesSection (scalarSection (T ^ (r + 1))) u) :
    ∃! w : L.sections, u = (T ^ r) • w ∧ IsResidual T w := by
  obtain ⟨w, hw⟩ := scalarSection_divides_iff.mp hr
  have hwu : DividesSection w u := by
    refine ⟨(T ^ r) • Hom.identity L, ?_⟩
    apply Subtype.ext
    funext x
    have hh := congrFun (congrArg Subtype.val hw) x
    simpa [Hom.mapSections_apply, Hom.identity_apply] using hh.symm
  have hmax : ¬ DividesSection (scalarSection T) w := by
    intro hh
    obtain ⟨z, hz⟩ := scalarSection_divides_iff.mp hh
    apply hr'
    apply scalarSection_divides_iff.mpr
    refine ⟨z, ?_⟩
    rw [hw, hz, smul_smul, pow_succ]
  have hres : IsResidual T w := ⟨by
    obtain ⟨n, hn⟩ := hu
    exact ⟨n, hwu.trans hn⟩, hmax⟩
  refine ⟨w, ⟨hw, hres⟩, ?_⟩
  intro z hz
  have hd' : Dense {x | (T ^ r) x ≠ 0} := by
    apply hd.mono
    intro x hx
    exact pow_ne_zero r hx
  exact smul_injective_of_dense hd' (hz.1.symm.trans hw)

variable {J : Type*} [Fintype J] [Nonempty J] {κ : J → Type*}
  {A : ∀ j, LineCocycle E M (κ j)} {s : ∀ j, (A j).sections} {m a : J → ℕ}

theorem Presents.existsUnique_residual (hT : Presents A s m (scalarSection T))
    (hu : Presents A s a u) (ht : HasTransverseArcs A s) (hm : ∀ j, 0 < m j)
    (hd : Dense {x | T x ≠ 0}) (k : ℕ) :
    ∃! w : (L.power k).sections, L.powSection u k = (T ^ fiberFloor m a k) • w ∧
      IsResidual T w := by
  apply LineCocycle.existsUnique_residual hd
  · obtain ⟨n, hn⟩ := hT.divides_pow hu hm k
    exact ⟨n, (divides_pow_scalarSection_iff n).mp hn⟩
  · apply (pow_scalarSection_divides_iff _).mp
    exact (hT.pow_divides_pow_iff hu ht hm _ _).mpr le_rfl
  · intro hn
    have hn' := (pow_scalarSection_divides_iff _).mpr hn
    have hle := (hT.pow_divides_pow_iff hu ht hm _ _).mp hn'
    omega

end ComplexGeometry.LineCocycle
