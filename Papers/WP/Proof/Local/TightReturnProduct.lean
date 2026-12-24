import Papers.WP.Proof.Local.TightReturnShift
import Papers.WP.Proof.Local.CoreMarking.Geometry

/-! The two returning words differ by the oriented primitive seam, with explicit lengths. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.GenuineChildCut.TightReturn
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CutTree
open WP.Geometry.HyperbolicModel Axial Axial.Classification WP.Geometry.HyperbolicCollar
open WP.V5.Stage1.FirstExteriorArc WP.V5.Stage1.CoherentLift
open WP.V5.Local.FN WP.V5.Local.BasedCarrier WP.V5.Local.ParabolicCut

variable {Γ : SurfaceGroup} {m : ℕ} {A : Fin m → PSLAxis Γ} (c : Vertex Γ A)
  (l : SL2Lift (Deck Γ)) [IsCancelSMul l.group ℍ]
local notation "W" => LiftedWall Γ A

local notation "pr" => OrbitSurface.projection l.group
local notation "C" => componentRegion Γ A c
open WP.V5.BoundaryRelabelProposal WP.V5.Local.CoreMarking

variable [DiscreteTopology l.group]

set_option maxHeartbeats 1600000 in
-- Choose a common inward frame and read its two adjacent boundary cycles.
theorem pair (ha : IsSimpleCut Γ A) (E F : W) (hne : E ≠ F)
    (a : ℝ → ℍ) (hi : Isometry a) (r : ℝ) (ht : CuspRun.Through c a 0 r)
    (hx : a 0 ∈ E.val) (hy : a r ∈ F.val)
    (ho : ∀ t ∈ Ioo 0 r, a t ∈ CutTree.cutOpen Γ A)
    (hin : InjOn (projection Γ ∘ a) (Ico 0 r))
    (hm : ∀ x ∈ E.val, ∀ y ∈ F.val, r ≤ dist x y)
    (hE : E.val ⊆ frontier (C))
    (d : Deck Γ) (hd : d • c = c) (he : moveWall Γ A d E = F)
    (v : ActualSimpleOriginalCurve Γ) (hv : range v.val.axis = E.val) :
    ∃ p q : Deck Γ, (p = v.val.deck ∨ p = v.val.deck⁻¹) ∧
      p • c = c ∧ q • c = c ∧ moveWall Γ A q E = F ∧
      physicalLength (q : PSL2) ≤ r + v.val.period ∧
      physicalLength ((q * p : Deck Γ) : PSL2) ≤ r + v.val.period ∧
      Drawn (l.equivalence.symm q) (l.equivalence.symm (q * p)⁻¹) := by
  have hr := ht.1
  obtain ⟨P,hP,hside⟩ := oriented c E v.val hv (a (r/2))
    (ht.2.2.2 _ ⟨half_pos hr, half_lt_self hr⟩)
  obtain ⟨s,hs⟩ := hP.symm.subset hx
  let u (t : ℝ) := conjugateAxis P (s+t)
  have hu : Isometry u := (isometry_conjugateAxis P).comp (isometry_add_left s)
  have hx' : a 0 = u 0 := by unfold u; rw [add_zero,hs]
  have hU : range u = E.val := by
    have h : Surjective (fun t => s + t) := fun z => ⟨z-s,by ring⟩
    exact (h.range_comp (conjugateAxis P)).trans hP
  have hu' := hU.trans hv.symm
  obtain ⟨p,hp,hps⟩ := along l v.val u hu hu'
  have hpc : p • c = c := by
    have h := TightBridgeArc.fixes A ha c E v.val hv hE
    rcases hp with rfl|rfl
    · exact h
    exact inv_smul_eq_iff.mpr h.symm
  obtain ⟨q,b,hb,hb',hqc,hq,hy'⟩ := place c l E F hne a hi r ht hx hy hm P hP
    u hU hx' v.val.period v.val.period_pos p hpc hps d hd he
  refine ⟨p,q,hp,hpc,hqc,hq,?_,?_,?_⟩
  · have h := return_bound u a hu hi r b 0 hr q q hy' (by rw [hx'])
    rw [sub_zero,abs_of_pos hb] at h
    exact h.trans (by linarith)
  · have h := return_bound u a hu hi r b v.val.period hr (q*p) q hy'
      (by rw [Subgroup.coe_mul,mul_smul,hx',hps,zero_add])
    rw [abs_of_neg (sub_neg.mpr hb')] at h
    exact h.trans (by linarith)
  have hiu := simple_shift l v u hu hu'
  have hlast : a r = (l.equivalence.symm q : SL(2, ℝ)) • u b :=
    hy'.trans (read l q _).symm
  have hn : (pr) (a 0) ≠ (pr) (a r) := by
    intro h
    apply hb.ne
    apply hiu ⟨le_rfl,v.val.period_pos⟩ ⟨hb.le,hb'⟩
    rw [hx',hy'] at h
    exact h.trans ((OrbitSurface.projection_eq_iff l.group _ _).mpr
      ⟨l.equivalence.symm q,(read l q _).trans rfl⟩).symm
  rw [map_inv,map_mul]
  refine returning u a hu hi v.val.period b r hb hb' hr (period l u _ p hps) hiu
    (closed l F a r hy ho hin hn) _ _ hx' hlast ?_ ?_ P s (fun _ => rfl) ?_ ?_
  · rw [read,hps,zero_add]
  · rintro t h ⟨z,hz⟩
    exact clear l E (ho t h) (hU.subset (mem_range_self z)) hz.symm
  · exact fun t h => hside _ (ht.2.2.2 t h)
  intro t h
  apply hside
  rw [← Subgroup.coe_inv, ← map_inv, read]
  exact stays c (inv_smul_eq_iff.mpr hqc.symm) (ht.2.2.2 t h)

end WP.V5.GenuineChildCut.TightReturn
end
