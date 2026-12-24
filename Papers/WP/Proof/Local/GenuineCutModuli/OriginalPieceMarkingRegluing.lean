import Papers.WP.Proof.Local.GenuineCutModuli.OriginalAmbientChamberDeck
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalOrientedLiftGerm
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualRegluingTransport

/-! Regluing positive original chamber markings along pointwise fixed
physical seams retains every induced child deck automorphism. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

open Set Filter Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.Geometry.HyperbolicModel.FiniteCut.OppositeRegluing

open MarkedCut
open WP.V5.Local.FN WP.V5.Local.MarkedReference
open WP.Geometry.HyperbolicCusps PrimitiveAxisBridge GlobalFactory ConvexDomain

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  {n r : ℕ} (κ : Fin r → Classes.Primitive Δ) (hi : Injective κ)
  (hs : ∀ e, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ e)).axis)
    (Ico 0 (Classes.length Δ (κ e))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))
  (hf : OrbitSurface.area Δ univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass Δ)

local notation "D" => cutData Δ κ hi hs hd hf β
local notation "F" => orderedCut Δ κ
local notation "z" c:max => GlobalFactory.lift Δ F ((componentEquiv Δ κ hi hs hd hf β).symm c)
local notation "hz" c:max => lift_mem Δ F ((componentEquiv Δ κ hi hs hd hf β).symm c)
local notation "C" c:max => pieceDomain Δ F (z c)
local notation "Ω" c:max => pieceGroup Δ F (z c)
local notation "U" c:max => cutComponent Δ F (z c)
local notation "π" => OrbitSurface.projection Δ
local notation "S" => Pieces Δ κ hi hs hd hf β
local notation "side₀" => side Δ κ hi hs hd hf β

/-- Simultaneous positive chamber markings, fixed on the physical seams,
glue to the original ambient automorphism. On every original chamber
its restriction equals the specified deck action up to one change of lift. -/
theorem exists_original_regluing_of_relative_piece_markings
    (f : S ≃ₜ S) (hSide : ∀ i j p, f (side₀ i j p) = side₀ i j p)
    (G : ∀ _ : Fin (D).components, ℍ ≃ₜ ℍ)
    (M : ∀ c : Fin (D).components, Ω c ≃* Ω c)
    (hIso : ∀ c, IsotopicToIdentity (G c))
    (hMap : ∀ c, MapsTo (G c) (U c) (U c))
    (hProjection : ∀ (c : Fin (D).components) (x : C c) (hx : G c x.val ∈ C c),
      f ⟨c,restrictedProjection _ _ x⟩ = ⟨c,restrictedProjection _ _ ⟨G c x.val,hx⟩⟩)
    (hM : ∀ c (a : Ω c) x, G c (a • x) = M c a • G c x) :
    ∃ (H : OrbitSurface Δ ≃ₜ OrbitSurface Δ) (A : ℍ ≃ₜ ℍ) (E : Δ ≃* Δ),
      IsotopicToIdentity A ∧
      (∀ y, π (A y) = H (π y)) ∧ (∀ (d : Δ) y, A (d • y) = E d • A y) ∧
      (∀ i t, H (π ((Classes.representative Δ (κ i)).axis t)) =
        π ((Classes.representative Δ (κ i)).axis t)) ∧
      ∀ c, ∃ d : Δ, ∀ a : Ω c,
        E (Subgroup.inclusion (pieceGroup_le Δ F (z c)) a) =
          d * Subgroup.inclusion (pieceGroup_le Δ F (z c)) (M c a) * d⁻¹ := by
  let fS := actualRegluingTransport Δ Δ κ hi hs hd hf β κ hi hs hd hf β f
    (Equiv.refl _) (fun _ => Equiv.refl _) (fun _ => Homeomorph.refl _) hSide
  have hLoc (c : Fin (D).components) (x : ℍ) (hx : x ∈ U c) :
      π (G c x) = fS (π x) := by
    let p : S := ⟨c,restrictedProjection _ _ ⟨x,subset_closure hx⟩⟩
    let q : S := ⟨c,restrictedProjection _ _ ⟨G c x,subset_closure (hMap c hx)⟩⟩
    have hp : ambientPoint Δ κ hi hs hd hf β p = π x := rfl
    have hq : ambientPoint Δ κ hi hs hd hf β q = π (G c x) := rfl
    rw [← hp,← hq,actualRegluingTransport_ambientPoint,
      hProjection c ⟨x,subset_closure hx⟩ (subset_closure (hMap c hx))]
  obtain ⟨⟨c,_⟩,_⟩ := cut_connected Δ κ hi hs hd hf β
  have hc : z c ∈ U c := mem_cutComponent Δ F (z c) (hz c)
  obtain ⟨A,E,hA,_,hProject,hDeck⟩ := original_oriented_SL_quotient_lift_of_oriented_germ
    Δ Δ fS (G c) (hIso c) (z c)
    (Filter.mem_of_superset ((cutComponent_open Δ F (z c)).mem_nhds hc) (hLoc c))
  refine ⟨fS,A,E,hA,hProject,hDeck,?_,?_⟩
  · intro i t
    let p := side₀ i 0 (t : AddCircle (Classes.length Δ (κ i)))
    have h := actualRegluingTransport_ambientPoint Δ Δ κ hi hs hd hf β κ hi hs hd hf β f
      (Equiv.refl _) (fun _ => Equiv.refl _) (fun _ => Homeomorph.refl _) hSide p
    change fS (ambientPoint Δ κ hi hs hd hf β p) = ambientPoint Δ κ hi hs hd hf β (f p) at h
    rw [show f p = p from hSide i 0 _,show ambientPoint Δ κ hi hs hd hf β p = _ from
      side_ambient_real Δ κ hi hs hd hf β i 0 t] at h
    exact h
  · intro j
    exact original_ambient_chamber_deck_conjugacy Δ Δ F (z j) (hz j)
      (Ω j) (pieceGroup_le Δ F (z j)) A (G j) E (M j) hDeck (hM j)
      (fun x hx => (hProject x).trans (hLoc j x hx).symm)

end WP.Geometry.HyperbolicModel.FiniteCut.OppositeRegluing
