import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourVertexCycles
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourFaceOrbits
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalRootedQuadrangulationRotation
import Mathlib.SetTheory.Cardinal.NatCard

/-! The genuine successor rotation has the actual faces and vertex
orbits of a spherical quadrangulation at the original tree cardinality. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation

open FiniteLabelledContour

private abbrev SuccessorStep {N : ℕ} (rot : Equiv.Perm (Dart N)) (d e : Dart N) :=
  e = rot d ∨ e = dartFlip d

universe u
variable {V : Type u} {N n : ℕ} (c : FiniteLabelledContour V N) (p : c.OppositeCornerPairing)
variable (hN : N = 2*n) (hV : Nat.card V = n+1)

local notation "R" => c.vertexRotation p
local notation "G" => c.contour.successorGraph
local notation "Steps" => Relation.ReflTransGen (SuccessorStep R)

include hN hV in
private theorem rotate_reaches (d e : Dart N) (h : c.dartVertex d = c.dartVertex e) :
    Steps d e := by
  obtain ⟨k,rfl⟩ := (c.vertexRotation_orbit_iff_dartVertex p n hN hV d e).mpr h
  clear h
  induction k with
  | zero => exact Relation.ReflTransGen.refl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.tail (Or.inl rfl)

include hN hV in
private theorem walk_dart_steps {x y : Option V} (w : (G).Walk x y) :
    ∀ d e, c.dartVertex d = x → c.dartVertex e = y → Steps d e := by
  induction w with
  | nil => exact fun d e hd he => rotate_reaches c p hN hV d e (hd.trans he.symm)
  | cons h w ih =>
    intro d e hd he
    obtain ⟨q,hq,hq'⟩ := (c.adjacent_iff_exists_dart _ _).mp h
    exact ((rotate_reaches c p hN hV d q (hd.trans hq.symm)).tail
      (Or.inr rfl)).trans (ih _ e hq' he)

include hN hV in
private theorem successor_dart_steps (d e : Dart N) : Steps d e := by
  have hr (x : Option V) : (G).Reachable x none := by
    cases x with
    | none => exact SimpleGraph.Reachable.refl _
    | some v =>
      apply SimpleGraph.Reachable.of_dist_ne_zero
      intro h
      have hDist := c.contour.successorGraph_dist_point v
      have hMin := c.contour.minimum_le v
      rw [h,Nat.cast_zero] at hDist
      omega
  obtain ⟨w⟩ := (hr (c.dartVertex d)).trans (hr (c.dartVertex e)).symm
  exact walk_dart_steps c p hN hV w d e rfl rfl

/-- Reindex the original darts by their known true size. -/
def quadDartEquiv : Dart N ≃ QuadDart n :=
  Equiv.prodCongr (finCongr hN) (Equiv.refl Bool)

private def quadRotation : Equiv.Perm (QuadDart n) :=
  (quadDartEquiv hN).symm.trans ((R).trans (quadDartEquiv hN))

private theorem quadDartEquiv_rotate (d : Dart N) :
    quadDartEquiv hN (R d) = quadRotation c p hN (quadDartEquiv hN d) := by
  simp [quadRotation]

theorem quadDartEquiv_flip (d : Dart N) :
    quadDartEquiv hN (dartFlip d) = quadEdgeFlip (quadDartEquiv hN d) := rfl

include hV in
private theorem quadRotation_vertex_iff (d e : QuadDart n) :
    (quadRotation c p hN).SameCycle d e ↔
      c.dartVertex ((quadDartEquiv hN).symm d) = c.dartVertex ((quadDartEquiv hN).symm e) := by
  have hs : Function.Semiconj (quadDartEquiv hN).symm (quadRotation c p hN) R := by
    intro x
    simp [quadRotation]
  rw [← c.vertexRotation_sameCycle_iff_dartVertex p n hN hV]
  constructor
  · intro hy
    obtain ⟨k,hk⟩ := hy.exists_nat_pow_eq
    refine ⟨(k : ℤ),?_⟩
    simp only [zpow_natCast,Equiv.Perm.coe_pow] at hk ⊢
    exact ((hs.iterate_right k d).symm).trans (congrArg (quadDartEquiv hN).symm hk)
  · intro hy
    obtain ⟨k,hk⟩ := hy.exists_nat_pow_eq
    refine ⟨(k : ℤ),?_⟩
    apply (quadDartEquiv hN).symm.injective
    simp only [zpow_natCast,Equiv.Perm.coe_pow] at hk ⊢
    exact (hs.iterate_right k d).trans hk

private theorem dartVertex_surjective : Function.Surjective c.dartVertex := by
  rintro (_ | v)
  · obtain ⟨v,hv⟩ := c.contour.minimum_attained
    obtain ⟨i,rfl⟩ := c.visits v
    have hi := (c.target_eq_none_iff i).mpr hv
    exact ⟨(i,true),by simp [FiniteLabelledContour.dartVertex,edgeTarget,hi]⟩
  · obtain ⟨i,rfl⟩ := c.visits v
    exact ⟨(i,false),rfl⟩

private def quadRotationVertexEquiv :
    Quotient (Equiv.Perm.SameCycle.setoid (quadRotation c p hN)) ≃ Option V :=
  Equiv.ofBijective
    (Quotient.lift (fun d => c.dartVertex ((quadDartEquiv hN).symm d))
      (fun d e h => (quadRotation_vertex_iff c p hN hV d e).mp h)) (by
    constructor
    · intro a b
      refine Quotient.inductionOn₂ a b fun d e he => ?_
      exact Quotient.sound ((quadRotation_vertex_iff c p hN hV d e).mpr he)
    · intro v
      obtain ⟨d,hd⟩ := dartVertex_surjective c v
      exact ⟨⟦quadDartEquiv hN d⟧,by simpa using hd⟩)

/-- At tree Euler cardinality the original successor construction gives
a spherical quadrangulation with its original rooted dart. -/
def successorRootedQuadRotation (root : Dart N) : RootedQuadRotation n where
  rotate := quadRotation c p hN
  rootDart := quadDartEquiv hN root
  connectedDarts d e := by
    have h := successor_dart_steps c p hN hV ((quadDartEquiv hN).symm d) ((quadDartEquiv hN).symm e)
    have hStep (a b : Dart N) (h : SuccessorStep R a b) :
        QuadDartStep (quadRotation c p hN) (quadDartEquiv hN a) (quadDartEquiv hN b) := by
      rcases h with rfl | rfl
      · exact Or.inl (quadDartEquiv_rotate c p hN a)
      · exact Or.inr (quadDartEquiv_flip hN a)
    have h' := Relation.ReflTransGen.lift (quadDartEquiv hN) hStep _ _ h
    change Relation.ReflTransGen (QuadDartStep (quadRotation c p hN))
      (quadDartEquiv hN ((quadDartEquiv hN).symm d))
      (quadDartEquiv hN ((quadDartEquiv hN).symm e)) at h'
    simpa only [Equiv.apply_symm_apply] using h'
  faceFour d := by
    let f : QuadDart n → QuadDart n := quadEdgeFlip.trans (quadRotation c p hN)
    let E := quadDartEquiv hN
    let x := E.symm d
    change (f^[4]) d = d ∧ ∀ k, 0 < k → k < 4 → (f^[k]) d ≠ d
    have hs : Function.Semiconj E (c.facePermutation p) f := by
      intro a
      change E (R (dartFlip a)) = quadRotation c p hN (quadEdgeFlip (E a))
      rw [←quadDartEquiv_flip hN a]
      exact quadDartEquiv_rotate c p hN (dartFlip a)
    have h := c.facePermutation_exact_four p x
    constructor
    · simpa [x,E] using ((hs.iterate_right 4 x).symm.trans (congrArg E h.1))
    · intro k h0 hk he
      apply h.2 k h0 hk
      apply E.injective
      exact (hs.iterate_right k x).trans (by simpa [x] using he)
  euler := by
    have : Finite V := Finite.of_surjective c.vertex c.visits
    rw [Nat.card_congr (quadRotationVertexEquiv c p hN hV),Finite.card_option,hV]

/-- Identify the actual vertices of the resulting rooted map with the
input tree vertices and its added distinguished vertex. -/
def successorRootedQuadVertexEquiv (root : Dart N) :
    (successorRootedQuadRotation c p hN hV root).Vertex ≃ Option V :=
  quadRotationVertexEquiv c p hN hV

@[simp] theorem successorRootedQuadVertexEquiv_mk (root d : Dart N) :
    successorRootedQuadVertexEquiv c p hN hV root ⟦quadDartEquiv hN d⟧ =
      c.dartVertex d := by
  change c.dartVertex ((quadDartEquiv hN).symm (quadDartEquiv hN d)) = c.dartVertex d
  rw [Equiv.symm_apply_apply]

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation
