module

public import AtiyahSinger.Topology.ComplexBundleRealOrientation
public import AtiyahSinger.Topology.RationalCohomologyOrientation

@[expose] public section

/-! Transport along a real-linear identification of a complex fiber,
allowing the dimension to be written in two different orders. -/

noncomputable section
namespace IndexInterop

open AtiyahSinger AtiyahSinger.ComplexBundle CategoryTheory Bundle

variable {m k : ℕ} {V Y : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def localDegree {Z : Type} [TopologicalSpace Z] [Zero Z] (h : m = k)
    (v : relativeSingularCohomology ℚ {u : Z | u ≠ 0} m) :
    relativeSingularCohomology ℚ {u : Z | u ≠ 0} k :=
  (eqToIso (congrArg (relativeSingularCohomology ℚ {u : Z | u ≠ 0}) h)).hom v

/-- Pull back the dual of the positive integral cycle, then rationalize.
The coordinate order is a hypothesis on two actual ordered bases. -/
theorem positive_fiber_transport (h : m = k) (L : V ≃L[ℝ] Y)
    (d : Module.Basis (Fin m) ℝ V) (c : Module.Basis (Fin k) ℝ Y)
    (hc : (d.map L.toLinearEquiv).reindex (finCongr h) = c) :
    relativeSingularCohomologyPullback ℚ (⟨L, L.continuous⟩ : C(V, Y))
      (A := {v : V | v ≠ 0}) (B := {w : Y | w ≠ 0})
      (fun _ hv hz ↦ hv (L.injective (hz.trans L.map_zero.symm))) k
      (relativeSingularCohomologyRationalization {w : Y | w ≠ 0} k
        (realOrientationClass c c.orientation)) =
      localDegree h (relativeSingularCohomologyRationalization {v : V | v ≠ 0} m
        (realOrientationClass d d.orientation)) := by
  subst k
  have hc' : d.map L.toLinearEquiv = c := by
    rw [← hc]
    apply DFunLike.ext _ _
    intro j
    rw [Module.Basis.reindex_apply]
    rfl
  have he : Orientation.map (Fin m) L.toLinearEquiv d.orientation = c.orientation := by
    rw [← hc', Module.Basis.orientation_map]
  have hp := realOrientationClass_pullback d d.orientation c c.orientation L he
  have hNat := relativeSingularCohomologyRationalization_naturality
    (⟨L, L.continuous⟩ : C(V, Y)) (A := {v : V | v ≠ 0}) (B := {w : Y | w ≠ 0})
    (fun _ hv hz ↦ hv (L.injective (hz.trans L.map_zero.symm))) m
    (realOrientationClass c c.orientation)
  exact hNat.symm.trans
    (congrArg (relativeSingularCohomologyRationalization {v : V | v ≠ 0} m) hp)

variable {X : Type} [TopologicalSpace X] {E : X → Type}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)] [TopologicalSpace (TotalSpace Unit E)]
  [IsFiniteRank E] (h : ContinuousHermitianMetric E)

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
theorem complex_fiber_positive (r : ℕ) (hr : ∀ x, Module.finrank ℂ (E x) = r)
    (x : X) (c : Module.Basis (Fin r) ℂ (E x)) :
    letI : ∀ x, NormedAddCommGroup (E x) := h.fiberNormedAddCommGroup
    letI : ∀ x, InnerProductSpace ℂ (E x) := h.fiberInnerProductSpace
    letI : ∀ x, InnerProductSpace ℝ (E x) := h.realFiberInnerProductSpace
    letI := nativeModelTopology E (EuclideanSpace ℝ (Fin (2 * r)))
    letI := h.realNativeFiberBundle r hr
    letI := h.realNativeVectorBundle r hr
    let d := complexBasisRealification c
    (h.complexCohomologyOrientation r hr).fiberClass x =
      realOrientationClass d d.orientation := by
  let : ∀ x, NormedAddCommGroup (E x) := h.fiberNormedAddCommGroup
  let : ∀ x, InnerProductSpace ℂ (E x) := h.fiberInnerProductSpace
  let : ∀ x, InnerProductSpace ℝ (E x) := h.realFiberInnerProductSpace
  let := nativeModelTopology E (EuclideanSpace ℝ (Fin (2 * r)))
  let := h.realNativeFiberBundle r hr
  let := h.realNativeVectorBundle r hr
  let d := complexBasisRealification c
  change _ = realOrientationClass d d.orientation
  rw [show d.orientation = h.complexRealOrientation r hr x from h.complexRealOrientation_basis r hr x c]
  exact geometricCohomologyOrientation_fiberClass (2 * r) E (h.complexRealOrientation r hr)
    (h.complexRealOrientation_locally_compatible r hr) x d

end IndexInterop
