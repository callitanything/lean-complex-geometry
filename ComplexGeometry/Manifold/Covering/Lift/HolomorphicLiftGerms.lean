module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.Sheaf.Smooth
public import Mathlib.Topology.Sheaves.EtaleSpace

/-! # Germs of holomorphic lifts of a map -/

@[expose] public noncomputable section
open CategoryTheory Opposite TopologicalSpace Function Filter Set
open scoped ContDiff Manifold Topology
namespace ComplexGeometry

variable {E X D B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace D] [ChartedSpace ℂ D]
  (p : X → B) (q : D → B)

/-- The equation for a local lift is a local condition. -/
def liftEquationPredicate : TopCat.LocalPredicate (fun _ : TopCat.of X ↦ D) where
  pred {U} s := ∀ x : U, q (s x) = p x.val
  res {U V} i s hs x := hs (Opens.inclusion i.le x)
  locality := by
    intro U s hs x
    obtain ⟨V, hx, i, hv⟩ := hs x
    exact hv ⟨x.val, hx⟩

variable (E) in
/-- Holomorphic local lifts form a sheaf of types. -/
def holomorphicLiftPredicate : TopCat.LocalPredicate (fun _ : TopCat.of X ↦ D) :=
  ((contDiffWithinAt_localInvariantProp (I := 𝓘(ℂ,E)) (I' := 𝓘(ℂ)) ∞).localPredicate X D).and
    (liftEquationPredicate p q)

variable (E) in
/-- The sheaf of holomorphic local lifts. -/
abbrev holomorphicLiftSheaf : TopCat.Sheaf (Type) (TopCat.of X) :=
  TopCat.subsheafToTypes (holomorphicLiftPredicate E p q)

variable (E) in
/-- The étale space of germs of holomorphic local lifts. -/
abbrev HolomorphicLiftSpace := (holomorphicLiftSheaf E p q).presheaf.EtaleSpace

variable (E) in
/-- The point over which the germ is defined. -/
def holomorphicLiftBase : HolomorphicLiftSpace E p q → X := fun y ↦ y.base

variable (E) in
/-- The value of a germ at its base point. -/
def holomorphicLiftValue (y : HolomorphicLiftSpace E p q) : D :=
  TopCat.stalkToFiber (holomorphicLiftPredicate E p q) y.base y.germ

/-- The base of a lift germ is its underlying stalk point. -/
theorem holomorphicLiftBase_apply (y : HolomorphicLiftSpace E p q) :
    holomorphicLiftBase E p q y = y.base := by
  unfold holomorphicLiftBase
  rfl

/-- The value of a lift germ is the evaluation of its underlying stalk element. -/
theorem holomorphicLiftValue_apply (y : HolomorphicLiftSpace E p q) :
    holomorphicLiftValue E p q y =
      TopCat.stalkToFiber (holomorphicLiftPredicate E p q) y.base y.germ := by
  unfold holomorphicLiftValue
  rfl

variable (E) in
/-- A smooth local lift defines a section of the sheaf of lifts. -/
def holomorphicLiftSection (U : Opens X) (s : U → D)
    (hs : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ s) (he : ∀ x, q (s x) = p x.val) :
    (holomorphicLiftSheaf E p q).presheaf.obj (op U) :=
  ⟨s, hs, he⟩

variable (E) in
/-- The underlying map of the section defined by a local lift. -/
theorem holomorphicLiftSection_val (U : Opens X) (s : U → D)
    (hs : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ s) (he : ∀ x, q (s x) = p x.val) :
    (holomorphicLiftSection E p q U s hs he).val = s := by
  unfold holomorphicLiftSection
  rfl

variable (E) in
/-- The germ of a section of lifts, as a point of the étale space. -/
def holomorphicLiftGerm (U : Opens X) (x : X) (hx : x ∈ U)
    (s : (holomorphicLiftSheaf E p q).presheaf.obj (op U)) : HolomorphicLiftSpace E p q :=
  ⟨x, (holomorphicLiftSheaf E p q).presheaf.germ U x hx s⟩

/-- The base of a represented germ is its point of definition. -/
theorem holomorphicLiftBase_germ (U : Opens X) (x : X) (hx : x ∈ U)
    (s : (holomorphicLiftSheaf E p q).presheaf.obj (op U)) :
    holomorphicLiftBase E p q (holomorphicLiftGerm E p q U x hx s) = x := rfl

theorem continuous_holomorphicLiftBase : Continuous (holomorphicLiftBase E p q) :=
  TopCat.Presheaf.EtaleSpace.continuous_base _

/-- Evaluation of a represented germ is evaluation of its local lift. -/
theorem holomorphicLiftValue_germ (U : Opens X) (x : X) (hx : x ∈ U)
    (s : (holomorphicLiftSheaf E p q).presheaf.obj (op U)) :
    holomorphicLiftValue E p q ⟨x, (holomorphicLiftSheaf E p q).presheaf.germ U x hx s⟩ =
      s.val ⟨x,hx⟩ :=
  TopCat.stalkToFiber_germ (holomorphicLiftPredicate E p q) U x hx s

theorem holomorphicLiftValue_eq (y : HolomorphicLiftSpace E p q) :
    q (holomorphicLiftValue E p q y) = p (holomorphicLiftBase E p q y) := by
  obtain ⟨U,hy,s,hs⟩ := (holomorphicLiftSheaf E p q).presheaf.exists_germ_eq y.germ
  rw [holomorphicLiftValue, ← hs, TopCat.stalkToFiber_germ]
  exact s.property.2 ⟨y.base, hy⟩

/-- Evaluation of a germ of holomorphic lifts is continuous on the étale space. -/
theorem continuous_holomorphicLiftValue [IsManifold 𝓘(ℂ,E) ∞ X]
    [IsManifold 𝓘(ℂ) ∞ D] : Continuous (holomorphicLiftValue E p q) := by
  rw [continuous_iff_continuousAt]
  intro y
  obtain ⟨U,hy,s,hs⟩ := (holomorphicLiftSheaf E p q).presheaf.exists_germ_eq y.germ
  have hsm : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ s.val := s.property.1
  rw [ContinuousAt, tendsto_def]
  intro V hV
  obtain ⟨W,hWV,hWopen,hyW0⟩ := mem_nhds_iff.mp hV
  have hyW : s.val ⟨y.base,hy⟩ ∈ W := by
    have hv := TopCat.stalkToFiber_germ (holomorphicLiftPredicate E p q) U y.base hy s
    change holomorphicLiftValue E p q y ∈ W at hyW0
    rw [holomorphicLiftValue, ← hs, hv] at hyW0
    exact hyW0
  have hU : IsOpen ((Subtype.val : U → X) '' (s.val ⁻¹' W)) :=
    U.isOpen.isOpenMap_subtypeVal _ (hWopen.preimage hsm.continuous)
  have hyU : y.base ∈ ((Subtype.val : U → X) '' (s.val ⁻¹' W)) :=
    ⟨⟨y.base,hy⟩,hyW,rfl⟩
  have hnear := (continuous_holomorphicLiftBase (E := E) p q).continuousAt.eventually (hU.mem_nhds hyU)
  have hsheet := y.eventually_nhds hy s hs
  filter_upwards [hnear,hsheet] with z hz hz'
  obtain ⟨u,hu,he⟩ := hz
  obtain ⟨hzU,hz'⟩ := hz'
  apply hWV
  rw [holomorphicLiftValue, hz', TopCat.stalkToFiber_germ]
  have hu' : (⟨z.base,hzU⟩ : U) = u := Subtype.ext he.symm
  rw [hu']
  exact hu

end ComplexGeometry
