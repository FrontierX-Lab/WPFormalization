import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourSignedInjective

/-! Exchanging the distinguished point with a uniform vertex of the
actual finite successor map preserves its remaining marked vertex. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.SignedPlaneTree

variable {m : ℕ} (hm : 0 < m)

abbrev PairSample (m : ℕ) := Σ s : SignedPlaneTree m, s.Point × s.Point
abbrev graph (s : SignedPlaneTree m) := (s.contour hm).contour.successorGraph

section Transport

variable {s t : SignedPlaneTree m}
  (g : RootedQuadRotation.Iso (s.rotation hm) (t.rotation hm))

def send (x : s.Point) : t.Point :=
  t.vertexEquiv hm (g.vertexMap ((s.vertexEquiv hm).symm x))

theorem send_inverse (x : s.Point) : send hm g.symm (send hm g x) = x := by
  unfold send
  rw [Equiv.symm_apply_apply, g.vertexMap_leftInverse, Equiv.apply_symm_apply]

theorem send_injective : Function.Injective (send hm g) :=
  Function.LeftInverse.injective (send_inverse hm g)

theorem send_right_inverse (x : t.Point) : send hm g (send hm g.symm x) = x := by
  unfold send
  rw [Equiv.symm_apply_apply, g.vertexMap_rightInverse, Equiv.apply_symm_apply]

theorem send_dist (x y : s.Point) :
    (t.graph hm).dist (send hm g x) (send hm g y) = (s.graph hm).dist x y := by
  unfold graph send
  rw [t.vertex_dist, g.vertexMap_dist, ← s.vertex_dist,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]

end Transport

/-- The comparison uses one and the same rooted isomorphism for all three points. -/
def Exchanges (x y : PairSample m) : Prop :=
  ∃ g : RootedQuadRotation.Iso (x.1.rotation hm) (y.1.rotation hm),
    send hm g none = y.2.1 ∧ send hm g x.2.1 = none ∧ send hm g x.2.2 = y.2.2

theorem Exchanges.symm {hm : 0 < m} {x y : PairSample m} (h : Exchanges hm x y) :
    Exchanges hm y x := by
  obtain ⟨g, hu, hv, hw⟩ := h
  exact ⟨g.symm, (congrArg (send hm g.symm) hv.symm).trans (send_inverse hm g _),
    (congrArg (send hm g.symm) hu.symm).trans (send_inverse hm g _),
    (congrArg (send hm g.symm) hw.symm).trans (send_inverse hm g _)⟩

theorem Exchanges.unique {hm : 0 < m} {x y z : PairSample m}
    (hy : Exchanges hm x y) (hz : Exchanges hm x z) : y = z := by
  obtain ⟨t, a, b⟩ := y
  obtain ⟨u, d, e⟩ := z
  obtain ⟨g, hg, hg', hgb⟩ := hy
  obtain ⟨f, hf, hf', hfe⟩ := hz
  change send hm g none = a at hg
  change send hm f none = d at hf
  change send hm g x.2.2 = b at hgb
  change send hm f x.2.2 = e at hfe
  have hgt : g.vertexMap ((x.1.vertexEquiv hm).symm x.2.1) = t.distinguished hm :=
    (t.vertexEquiv hm).eq_symm_apply.mpr hg'
  have hfu : f.vertexMap ((x.1.vertexEquiv hm).symm x.2.1) = u.distinguished hm :=
    (u.vertexEquiv hm).eq_symm_apply.mpr hf'
  have hs : t = u := by
    apply eq_of_pointed_iso hm t u (g.symm.trans f)
    rw [← hgt, ← hfu]
    let v := (x.1.vertexEquiv hm).symm x.2.1
    change (g.symm.trans f).vertexMap (g.vertexMap v) = f.vertexMap v
    have hcomp (w : (t.rotation hm).Vertex) :
        (g.symm.trans f).vertexMap w = f.vertexMap (g.symm.vertexMap w) := by
      obtain ⟨k, rfl⟩ := Quotient.exists_rep w
      rfl
    rw [hcomp, g.vertexMap_leftInverse]
  subst u
  have heq : g = f := g.unique f
  subst f
  exact congrArg (Sigma.mk t) (Prod.ext (hg.symm.trans hf) (hgb.symm.trans hfe))

/-- The new signed tree is the one decoded from the original rotation
with the first extra vertex declared to be the distinguished point. -/
def exchange (x : PairSample m) : PairSample m :=
  let g := x.1.repointIso hm x.2.1
  ⟨x.1.repoint hm x.2.1, send hm g.symm none, send hm g.symm x.2.2⟩

theorem exchanges_exchange (x : PairSample m) : Exchanges hm x (exchange hm x) := by
  let g := x.1.repointIso hm x.2.1
  refine ⟨g.symm, rfl, ?_, rfl⟩
  have hg : send hm g none = x.2.1 :=
    (congrArg (x.1.vertexEquiv hm) (x.1.repointIso_distinguished hm x.2.1)).trans
      ((x.1.vertexEquiv hm).apply_symm_apply _)
  exact (congrArg (send hm g.symm) hg.symm).trans (send_inverse hm g none)

theorem exchange_involutive : Function.Involutive (exchange hm) :=
  fun x => (exchanges_exchange hm (exchange hm x)).unique (exchanges_exchange hm x).symm

/-- The finite repointing is a bijection without dividing by automorphism counts. -/
def exchangeEquiv : Equiv.Perm (PairSample m) :=
  ⟨exchange hm, exchange hm, exchange_involutive hm, exchange_involutive hm⟩

def markedDist (x : PairSample m) : ℕ := (x.1.graph hm).dist x.2.1 x.2.2

def minimumDist (x : PairSample m) : ℕ := (x.1.graph hm).dist none x.2.2

/-- On each exchanged sample, the original two-point distance is the
distance from the new distinguished vertex to the retained mark. -/
theorem exchange_dist (x : PairSample m) :
    minimumDist hm (exchangeEquiv hm x) = markedDist hm x := by
  have h : Exchanges hm x (exchangeEquiv hm x) := exchanges_exchange hm x
  obtain ⟨g, _, hv, hw⟩ := h
  unfold minimumDist markedDist
  rw [← hv, ← hw, send_dist]

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.SignedPlaneTree
