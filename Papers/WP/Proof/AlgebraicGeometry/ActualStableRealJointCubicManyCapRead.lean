import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicManyCapCompose

/-! Forget one label while retaining an arbitrary permutation on the others. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.ManyCap

open WP.Geometry.Prestable WP.Geometry.Cohomology ComplexEtale Pieces StableMarkedFamilyOver
open Forget Clutch.Contract Forget.Tail Filter
open scoped _root_.Topology ContDiff

local notation "K" => Spec (CommRingCat.of ℂ)
local notation "o" => IsLocalRing.closedPoint ℂ

variable {g n : ℕ}

open JointCap
variable {m : ℕ}

theorem delete_transport {D C : StableMarkedCurveFamily K g (n + 1)}
    {A B G : StableMarkedCurveFamily K g n} {ρ : Equiv.Perm (Fin n)}
    (h : deletes D A) (h' : deletes C B)
    (e : D ⟶ relabelStableFamily C (liftFix0 ρ))
    (f : A ⟶ relabelStableFamily G ρ) : Nonempty (G ⟶ B) := by
  obtain ⟨a,ha,ma⟩ := h
  obtain ⟨b,hb,mb⟩ := h'
  let r : D.prestable.curve ≅ C.prestable.curve := e.iso
  let s : A.prestable.curve ≅ G.prestable.curve := f.iso
  have hr : r.hom ≫ C.prestable.projection = D.prestable.projection := e.hom_over
  have hs : s.hom ≫ G.prestable.projection = A.prestable.projection := f.hom_over
  refine ⟨⟨s.symm ≪≫ a.symm ≪≫ r ≪≫ b, ?_, fun j => ?_⟩⟩
  · simp only [Iso.trans_hom,Iso.symm_hom,Category.assoc,hb,hr,← ha,Iso.inv_hom_id_assoc,← hs]
  obtain ⟨i,rfl⟩ := ρ.surjective j
  have hm : D.prestable.marks i.succ ≫ r.hom =
      C.prestable.marks (liftFix0 ρ i.succ) := e.marks _
  rw [lift_succ] at hm
  have hn : A.prestable.marks i ≫ s.hom = G.prestable.marks (ρ i) := f.marks _
  simp only [Iso.trans_hom,Iso.symm_hom,← hn,← ma,Category.assoc,Iso.hom_inv_id_assoc]
  rw [← Category.assoc,hm,mb]
open Drop
open Collision (stable_succ)
attribute [local instance] finiteType
variable (hr : 2 < 2 * g + n)

local notation "h₁" => stable_succ hr
local notation "h₂" => stable_succ h₁
local notation "d₁" => WP.dimension g (n + 1)
local notation "d₂" => WP.dimension g (n + 2)
local notation "J₁" => Index (families h₁)
local notation "J₂" => Index (families h₂)
local notation "V₁" => RealModel d₁
local notation "V₂" => RealModel d₂
local notation "c₁" => complexify d₁
local notation "c₂" => complexify d₂
local notation "Q₁" => source hr
local notation "Q₂" => source h₁
local notation "Y₁" => realDiagram (arrows hr)
local notation "Y₂" => realDiagram (arrows h₁)
local notation "F" => Drop.forget h₁

open Transfer Forget.Descent Physical OpenSmoothChartArrows WP.External WP.External.TopPairing

local notation "SW" => movedClosed (arrows h₁) (atlas h₂) h₂ (swapFresh n) 2
local notation "M₁" => MarkedMap.map (markedProjection h₁)
local notation "T₁" => promote (inside hr)

theorem upper_read (w : (Y₁).closedForms 2) {i : J₂} {x : V₂}
    (hx : x ∈ (Y₂).chart i) :
    ∃ (j : J₁) (p : V₂ → V₁), ContDiffAt ℝ ∞ p x ∧ p x ∈ (Y₁).chart j ∧
      (upper hr w).val.val i x =
        (w.val.val j (p x)).compContinuousLinearMap (fderiv ℝ p x) ∧
      ∀ᶠ y in 𝓝 x, Smooth ((Q₂).curve i (c₂ y)).prestable.projection →
        deletes ((Q₂).curve i (c₂ y)) ((Q₁).curve j (c₁ (p y))) := by
  let v := (M₁).onChart i
  have hv : ContDiffAt ℝ ∞ v x := ((M₁).smooth i).contDiffAt
    (((Y₂).chartOpen i).mem_nhds hx)
  obtain ⟨j,b,hb⟩ := path_to (inside hr) ((M₁).mapsChart i hx)
  have h := hb.self_of_nhds
  refine ⟨j,b ∘ v,h.1.comp x hv,h.2.1,?_,?_⟩
  · rw [upper,LocalMap.closed_apply _ _ _ _ hx]
    change (Transfer.value (inside hr) w.val _ _).compContinuousLinearMap _ = _
    rw [value_read _ _ ((M₁).mapsChart i hx) h,
      fderiv_comp x (h.1.differentiableAt (by simp)) (hv.differentiableAt (by simp))]
    rfl
  filter_upwards [((Y₂).chartOpen _).mem_nhds hx, hv.continuousAt.eventually hb]
    with y hy hb' hs
  have hdel : deletes ((Q₂).curve i (c₂ y)) ((Q₁).curve ((M₁).onIndex i) (c₁ (v y))) := by
    rw [(inside hr).same]
    exact deletes_at (F) hy hs
  obtain ⟨a,ha,ma⟩ := hdel
  rw [Function.comp_apply]
  let e := hb'.2.2.self_of_nhds.some
  refine ⟨a ≪≫ e.iso,?_,fun k => ?_⟩
  · rw [Iso.trans_hom,Category.assoc,e.hom_over]
    exact ha
  rw [Iso.trans_hom,← Category.assoc,ma]
  exact e.marks k

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.ManyCap
