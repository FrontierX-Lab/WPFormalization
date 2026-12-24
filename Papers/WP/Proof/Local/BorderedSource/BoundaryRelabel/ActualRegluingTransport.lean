import Papers.WP.Proof.Topology.ActualNaturalRegluingHomeomorph
import Papers.WP.Proof.Local.BorderedSource.ReferenceMarkingLift

/-! Transport actual geodesic regluing through compatible maps of the
original finite pieces, preserving the full opposite-side quotient. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.Geometry.HyperbolicModel.FiniteCut.OppositeRegluing

open WP.Geometry.HyperbolicCusps PrimitiveAxisBridge MarkedCut
open WP.V5.Local.FN WP.V5.Local.BorderedSource
open ConvexDomain FiniteCut.GlobalFactory
open WP.External.ShortFillingGeometry

variable (Δ Λ : Subgroup SL(2,ℝ))
  [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] [DiscreteTopology Λ] [IsCancelSMul Λ ℍ]
  {n k m l : ℕ}
  (κ : Fin k → Classes.Primitive Δ) (hi : Function.Injective κ)
  (hs : ∀ i, Set.InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ i)).axis)
    (Ico 0 (Classes.length Δ (κ i))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))
  (hf : OrbitSurface.area Δ univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass Δ)
  (eta : Fin l → Classes.Primitive Λ) (ji : Function.Injective eta)
  (js : ∀ i, Set.InjOn (OrbitSurface.projection Λ ∘ (Classes.representative Λ (eta i)).axis)
    (Ico 0 (Classes.length Λ (eta i))))
  (jd : ∀ i j, i ≠ j → Disjoint (Classes.trace Λ (eta i)) (Classes.trace Λ (eta j)))
  (jf : OrbitSurface.area Λ univ ≠ ⊤) (γ : Fin m ≃ ParabolicCuspClass Λ)

local notation "S" => Pieces Δ κ hi hs hd hf β
local notation "T" => Pieces Λ eta ji js jd jf γ
local notation "s" => side Δ κ hi hs hd hf β
local notation "t" => side Λ eta ji js jd jf γ
local notation "A" => PairStep Δ κ hi hs hd hf β
local notation "B" => PairStep Λ eta ji js jd jf γ

variable (f : Pieces Δ κ hi hs hd hf β ≃ₜ Pieces Λ eta ji js jd jf γ)
  (e : Fin k ≃ Fin l) (sign : Fin k → Equiv.Perm (Fin 2))
  (phase : ∀ i : Fin k, AddCircle (Classes.length Δ (κ i)) ≃ₜ AddCircle (Classes.length Λ (eta (e i))))

private theorem paired_side_eqvGen (i : Fin l) (j v : Fin 2) (hn : j ≠ v)
    (p : AddCircle (Classes.length Λ (eta i))) :
    Relation.EqvGen B (t i j p) (t i v p) := by
  fin_cases j <;> fin_cases v
  · exact (hn rfl).elim
  · exact .rel _ _ ⟨i,p,rfl,rfl⟩
  · exact .symm _ _ (.rel _ _ ⟨i,p,rfl,rfl⟩)
  · exact (hn rfl).elim

/-- Exact matching of the full ordered side circles transports the generated
opposite relation, even when a designated seam interchanges the two sides. -/
theorem actual_regluing_transport_pairing
    (hSide : ∀ i j p, f (s i j p) = t (e i) (sign i j) (phase i p))
    (x y : S) :
    pairingSetoid Δ κ hi hs hd hf β x y ↔ pairingSetoid Λ eta ji js jd jf γ (f x) (f y) := by
  change Relation.EqvGen A x y ↔ Relation.EqvGen B (f x) (f y)
  have hFor (x y : S) (h : A x y) : Relation.EqvGen B (f x) (f y) := by
    obtain ⟨i,p,rfl,rfl⟩ := h
    rw [hSide,hSide]
    exact paired_side_eqvGen Λ eta ji js jd jf γ (e i) _ _ ((sign i).injective.ne (by decide)) (phase i p)
  have hBack (x y : T) (h : B x y) : Relation.EqvGen A (f.symm x) (f.symm y) := by
    obtain ⟨i,p,rfl,rfl⟩ := h
    obtain ⟨j,rfl⟩ := e.surjective i
    obtain ⟨w,rfl⟩ := (phase j).surjective p
    let j₀ := (sign j).symm 0
    let j₁ := (sign j).symm 1
    have h₀ : f (s j j₀ w) = t (e j) 0 (phase j w) := by
      rw [hSide,(sign j).apply_symm_apply]
    have h₁ : f (s j j₁ w) = t (e j) 1 (phase j w) := by
      rw [hSide,(sign j).apply_symm_apply]
    rw [← h₀,← h₁,f.symm_apply_apply,f.symm_apply_apply]
    exact paired_side_eqvGen Δ κ hi hs hd hf β j _ _ ((sign j).symm.injective.ne (by decide)) w
  constructor
  · intro h
    induction h with
    | rel x y h => exact hFor x y h
    | refl x => exact .refl _
    | symm x y h ih => exact .symm _ _ ih
    | trans x y z h h' ih ih' => exact .trans _ _ _ ih ih'
  · intro h
    have hh (u v : T) (h : Relation.EqvGen B u v) : Relation.EqvGen A (f.symm u) (f.symm v) := by
      induction h with
      | rel x y h => exact hBack x y h
      | refl x => exact .refl _
      | symm x y h ih => exact .symm _ _ ih
      | trans x y z h h' ih ih' => exact .trans _ _ _ ih ih'
    simpa only [Homeomorph.symm_apply_apply] using hh _ _ h

/-- The resulting ambient homeomorphism is the actual natural regluing
homeomorphism on the original two complete quotient surfaces. -/
def actualRegluingTransport
    (hSide : ∀ i j p, f (s i j p) = t (e i) (sign i j) (phase i p)) :
    (CompleteFiniteType.completeBorderedGeometry Δ hf).surface.Point ≃ₜ
      (CompleteFiniteType.completeBorderedGeometry Λ jf).surface.Point :=
  (regluingHomeomorph Δ κ hi hs hd hf β).symm.trans
    ((Homeomorph.Quotient.congr f
      (actual_regluing_transport_pairing Δ Λ κ hi hs hd hf β eta ji js jd jf γ f e sign phase hSide)).trans
      (regluingHomeomorph Λ eta ji js jd jf γ))

theorem actualRegluingTransport_ambientPoint
    (hSide : ∀ i j p, f (s i j p) = t (e i) (sign i j) (phase i p))
    (x : S) :
    actualRegluingTransport Δ Λ κ hi hs hd hf β eta ji js jd jf γ f e sign phase hSide
      (ambientPoint Δ κ hi hs hd hf β x) = ambientPoint Λ eta ji js jd jf γ (f x) := by
  rw [← regluingHomeomorph_mk]
  change regluingHomeomorph Λ eta ji js jd jf γ
    (Homeomorph.Quotient.congr f
      (actual_regluing_transport_pairing Δ Λ κ hi hs hd hf β eta ji js jd jf γ f e sign phase hSide)
      ((regluingHomeomorph Δ κ hi hs hd hf β).symm
        (regluingHomeomorph Δ κ hi hs hd hf β (Quotient.mk _ x)))) = _
  rw [Homeomorph.symm_apply_apply]
  exact regluingHomeomorph_mk Λ eta ji js jd jf γ (f x)

/-- If the exact piece map agrees with one common original plane germ,
its true ambient regluing lifts to an oriented homeomorphism intertwining
the two literal deck groups. -/
theorem actual_regluing_transport_oriented_lift
    (hSide : ∀ i j p, f (s i j p) = t (e i) (sign i j) (phase i p))
    (c : Fin (cutData Δ κ hi hs hd hf β).components)
    (d : Fin (cutData Λ eta ji js jd jf γ).components)
    (U : Set ℍ) (x : ℍ) (hU : IsOpen U) (hx : x ∈ U)
    (hC : U ⊆ pieceDomain Δ (orderedCut Δ κ) (GlobalFactory.lift Δ (orderedCut Δ κ) ((componentEquiv Δ κ hi hs hd hf β).symm c)))
    (hD : U ⊆ pieceDomain Λ (orderedCut Λ eta) (GlobalFactory.lift Λ (orderedCut Λ eta) ((componentEquiv Λ eta ji js jd jf γ).symm d)))
    (hLocal : ∀ (z : ℍ) (hz : z ∈ U),
      f ⟨c,
        restrictedProjection _ _ ⟨z,hC hz⟩⟩ =
      ⟨d,
        restrictedProjection _ _ ⟨z,hD hz⟩⟩) :
    ∃ (H : ℍ ≃ₜ ℍ) (M : Δ ≃* Λ), IsotopicToIdentity H ∧
      (∀ z, OrbitSurface.projection Λ (H z) =
        actualRegluingTransport Δ Λ κ hi hs hd hf β eta ji js jd jf γ f e sign phase hSide
          (OrbitSurface.projection Δ z)) ∧
      ∀ (a : Δ) z, H (a • z) = (M a) • H z := by
  let G := actualRegluingTransport Δ Λ κ hi hs hd hf β eta ji js jd jf γ f e sign phase hSide
  have hG : ∀ᶠ z in nhds x, OrbitSurface.projection Λ z = G (OrbitSurface.projection Δ z) := by
    filter_upwards [hU.mem_nhds hx] with z hz
    let p : S := ⟨c,restrictedProjection _ _ ⟨z,hC hz⟩⟩
    let q : T := ⟨d,restrictedProjection _ _ ⟨z,hD hz⟩⟩
    have hp : ambientPoint Δ κ hi hs hd hf β p = OrbitSurface.projection Δ z := rfl
    have hq : ambientPoint Λ eta ji js jd jf γ q = OrbitSurface.projection Λ z := rfl
    rw [← hp,actualRegluingTransport_ambientPoint,hLocal z hz,hq]
  obtain ⟨H,M,_hx,hGerm,hProject,hDeck⟩ :=
    original_SL_quotients_homeomorph_lift_of_common_local_id Δ Λ G x hG
  exact ⟨H,M,WP.Topology.PlaneIsotopy.isotopicToIdentity_of_eventuallyEq H x hGerm,hProject,hDeck⟩

#print axioms actual_regluing_transport_pairing
#print axioms actualRegluingTransport_ambientPoint
#print axioms actual_regluing_transport_oriented_lift

end WP.Geometry.HyperbolicModel.FiniteCut.OppositeRegluing
