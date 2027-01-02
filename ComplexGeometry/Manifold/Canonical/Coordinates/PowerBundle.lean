module

public import ComplexGeometry.Manifold.Canonical.Coordinates.Transition
public import ComplexGeometry.Manifold.Canonical.Section.Power
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import CompactSections
public import ComplexGeometry.Manifold.Canonical.Ring.Compact

/-!
# Holomorphic line bundles for all integral powers

We glue a copy of the complex line over each chart by the corresponding power of
the determinant of the change of coordinates. Holomorphic sections of the resulting
vector bundle are linearly equivalent to our atlas model. In particular every such
space over a compact complex manifold is finite-dimensional.
-/

@[expose] public noncomputable section

open Bundle Set Module
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  (m : ℤ)

/-- Glue the canonical power by its holomorphic cocycle. -/
def powerBundleCore : VectorBundleCore ℂ M ℂ M where
  baseSet p := (chartAt E p).source
  isOpen_baseSet p := (chartAt E p).open_source
  indexAt := id
  mem_baseSet_at := mem_chart_source E
  coordChange p q x := (transition E p q x ^ m) • ContinuousLinearMap.id ℂ ℂ
  coordChange_self p x hx v := by simp [transition_self hx]
  continuousOn_coordChange p q :=
    (contMDiffOn_transition_zpow (E := E) p q m).continuousOn.smul continuousOn_const
  coordChange_comp p q r x hx v := by
    change transition E q r x ^ m * (transition E p q x ^ m * v) =
      transition E p r x ^ m * v
    rw [transition_comp hx.1.1 hx.1.2 hx.2, mul_zpow, mul_assoc]

instance powerBundleCore_isContMDiff :
    (powerBundleCore E M m).IsContMDiff 𝓘(ℂ, E) ∞ where
  contMDiffOn_coordChange p q :=
    (contMDiffOn_transition_zpow (E := E) p q m).smul
      (contMDiffOn_const (c := ContinuousLinearMap.id ℂ ℂ))

/-- In the preferred trivialization at each point, the stored value is precisely the
value of the section of the glued bundle in that fiber. -/
def powerSectionsEquiv :
    canonicalPower E M m ≃ₗ[ℂ]
      ContMDiffSection 𝓘(ℂ, E) ℂ ∞ (powerBundleCore E M m).Fiber where
  toFun f := ⟨fun x ↦ f.val x, by
    intro p
    apply (contMDiffAt_section_iff (E := (powerBundleCore E M m).Fiber) p).mpr
    exact (f.property p).contMDiffAt ((chartAt E p).open_source.mem_nhds (mem_chart_source E p))⟩
  invFun g := ⟨fun x ↦ g x, by
    intro p
    let e := (powerBundleCore E M m).localTriv p
    have : MemTrivializationAtlas e := ⟨p, rfl⟩
    have hmap : MapsTo (fun x ↦ TotalSpace.mk' ℂ x (g x)) (chartAt E p).source e.source :=
      fun x hx ↦ hx
    exact ((e.contMDiffOn_iff hmap).mp g.contMDiff.contMDiffOn).2⟩
  left_inv f := rfl
  right_inv g := rfl
  map_add' f g := rfl
  map_smul' c f := rfl

/-- All holomorphic pluricanonical and antipluricanonical section spaces on a
compact Hausdorff complex manifold are finite-dimensional. -/
theorem finiteDimensional_canonicalPower [T2Space M] [CompactSpace M] :
    FiniteDimensional ℂ (canonicalPower E M m) := by
  have := CompactSections.finiteDimensional_holomorphic_sections (E := E) (F := ℂ)
    (powerBundleCore E M m).Fiber
  exact (powerSectionsEquiv E M m).symm.finiteDimensional

end ComplexGeometry
