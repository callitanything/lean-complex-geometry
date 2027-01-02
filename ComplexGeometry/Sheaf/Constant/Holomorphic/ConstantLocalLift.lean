module

import ComplexGeometry.Sheaf.Constant.Restriction.ConstantGluing
import ComplexGeometry.Sheaf.Constant.Restriction.ConstantTubeEdge
import ComplexGeometry.Fibration.Tube.Comparison.TubeCycle
public import ComplexGeometry.Fibration.Tube.Comparison.ProperFiber
public import ComplexGeometry.Topology.FiberBundle.Restriction.TubeCohomology

/-!
# Lifting a collection of uniquely prescribed cohomology classes on the fibers
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology

namespace ComplexGeometry

namespace DirectImage

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
  [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  (p : C(X, B)) {P : Type} [AddCommGroup P]
  (J : InjectiveResolution (GX (TopCat.of X) P))

attribute [local instance] push_leftExact push_additive enough has_ext

variable (hp : IsProperMap p)

include hp

/-- A fiberwise condition that determines at most one class can be
checked locally on tubes. No compatibility choices remain on overlaps. -/
theorem existsUnique_constantSection_of_local_lift
    (Q : ∀ b : B, fiberCohomology p b P → Prop)
    (hu : ∀ b x y, Q b x → Q b y → x = y)
    (hl : ∀ a : B, ∃ U : Opens B, a ∈ U ∧
      ∃ x : Hs (GX (TopCat.of (Opens.comap p U)) P) 1, ∀ (b : B) (hb : b ∈ U),
        Q b (BaseMap.pullConstant (TopCat.ofHom (inclusionInTube p (U := U) ⟨b, hb⟩)) P 1 x)) :
    ∃! s : S (constantImage p P 1).obj ⊤,
      ∀ b : B, Q b (constantValue p J hp b (U := ⊤) trivial s) := by
  classical
  choose W hW α hα using hl
  let x (b : B) : fiberCohomology p b P :=
    BaseMap.pullConstant (TopCat.ofHom (inclusionInTube p (U := W b) ⟨b, hW b⟩)) P 1 (α b)
  have hx (b : B) : Q b (x b) := hα b b (hW b)
  have hlocal : ∀ b : (⊤ : Opens B), ∃ (V : Opens B) (e : V ≤ ⊤), b.val ∈ V ∧
      ∃ t : S (constantImage p P 1).obj V, ∀ a : V,
        constantValue p J hp a.val a.property t = x a.val := by
    intro b
    let : ParacompactSpace ↥(Opens.comap p (W b.val)) := paracompact_open _
    refine ⟨W b.val, le_top, hW b.val, constantTubeEdge p J (W b.val) (α b.val), ?_⟩
    intro a
    apply hu a.val _ _
    · rw [constantValue_constantTubeEdge]
      exact hα b.val a.val a.property
    · exact hx a.val
  obtain ⟨s, hs, hsuniq⟩ := existsUnique_constantSection p J hp
    (U := ⊤) (fun b ↦ x b.val) hlocal
  refine ⟨s, ?_, ?_⟩
  · intro b
    rw [hs ⟨b, trivial⟩]
    exact hx b
  · intro t ht
    apply hsuniq
    intro b
    exact hu b.val _ _ (ht b.val) (hx b.val)

end DirectImage

end ComplexGeometry
