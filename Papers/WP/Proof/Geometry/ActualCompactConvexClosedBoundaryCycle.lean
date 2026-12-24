import Papers.WP.Proof.Geometry.ActualCompactConvexClosedSeamOrientation
import Mathlib.Topology.Order.DenselyOrdered

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open CategoryTheory CategoryTheory.Limits Set Metric unitInterval _root_.Topology

namespace WP.Topology.RationalNativeGraph

/-- A genuine interval homeomorphism sends open parameters to open parameters. -/
lemma intervalHomeomorph_mem_open (φ : I ≃ₜ I) (t : I)
    (ht : 0 < (t : ℝ) ∧ (t : ℝ) < 1) :
    0 < (φ t : ℝ) ∧ (φ t : ℝ) < 1 := by
  obtain ⟨r, h₀, h₁⟩ := intervalHomeomorph_endpoints φ
  have ht₀ : t ≠ 0 := fun h => by simpa [h] using ht.1
  have ht₁ : t ≠ 1 := fun h => by simpa [h] using ht.2
  have hφ₀ : φ t ≠ 0 := by
    cases r
    · have h : φ 0 = 0 := by simpa [turn] using h₀
      exact fun hh => ht₀ (φ.injective (hh.trans h.symm))
    · have h : φ 1 = 0 := by simpa [turn] using h₁
      exact fun hh => ht₁ (φ.injective (hh.trans h.symm))
  have hφ₁ : φ t ≠ 1 := by
    cases r
    · have h : φ 1 = 1 := by simpa [turn] using h₁
      exact fun hh => ht₁ (φ.injective (hh.trans h.symm))
    · have h : φ 0 = 1 := by simpa [turn] using h₀
      exact fun hh => ht₀ (φ.injective (hh.trans h.symm))
  exact ⟨lt_of_le_of_ne (φ t).property.1 (fun h => hφ₀ (Subtype.ext h.symm)),
    lt_of_le_of_ne (φ t).property.2 (fun h => hφ₁ (Subtype.ext h))⟩

end WP.Topology.RationalNativeGraph

namespace WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces
open WP.Geometry.HyperbolicDirichlet WP.Topology.RationalNativeGraph

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (C : Set ℍ) (o : ℍ) (hInv : Invariant Γ C) (hc : IsClosed C)
variable {ι : Type*} [Fintype ι] (f : ι → ℂ →ᴬ[ℝ] ℝ)
variable (hcompact : IsCompact (affineRegion f))
variable (hmodel : klein '' fundamentalDomain Γ C o = affineRegion f)
variable (hcenter : klein o ∈ interior (affineRegion f))

include hInv hc in
omit [DiscreteTopology Γ] in
/-- Equality of genuine arc parameters is recovered on open parameters and then
by density at the endpoints. No injectivity of a whole closed quotient loop is used. -/
lemma actualNativeArc_parameter_unique (j : ProjectedFace Γ C o f) (φ ψ : I ≃ₜ I)
    (he : ∀ t, actualNativeArc Γ C o f hcompact hmodel j (φ t) =
      actualNativeArc Γ C o f hcompact hmodel j (ψ t)) :
    (φ : I → I) = ψ := by
  have hdense : Dense (Ioo (0 : I) 1) := by
    rw [dense_iff_closure_eq, closure_Ioo (by
      intro h
      exact (zero_ne_one : (0 : ℝ) ≠ 1) (congrArg Subtype.val h))]
    exact unitInterval.univ_eq_Icc.symm
  apply φ.continuous.ext_on hdense ψ.continuous
  intro t ht
  exact (actualNativeArc_fibers Γ C o f hcompact hmodel hInv hc j j (φ t) (ψ t)
    (intervalHomeomorph_mem_open ψ t ⟨ht.1, ht.2⟩) (he t)).2

include hInv hc in
omit [DiscreteTopology Γ] in
/-- The actual selected parameters commute with the actual deck reparametrization,
as full real interval maps, including when a projected edge has equal endpoint values. -/
lemma frontierParameter_deck (e d : TrueFace f) (z : ℍ)
    (hz : klein z ∈ faceOpen f hcompact e) (γ : Γ)
    (hw : klein (γ • z) ∈ faceOpen f hcompact d)
    (hidx : trueFaceProjectionIndex Γ C o f e = trueFaceProjectionIndex Γ C o f d) :
    (frontierParameter Γ C o hInv hc f hcompact hmodel e : I → I) =
      (deckFaceParameter Γ C o f hcompact hmodel hInv e d z hz γ hw).trans
        (frontierParameter Γ C o hInv hc f hcompact hmodel d) := by
  apply actualNativeArc_parameter_unique Γ C o hInv hc f hcompact hmodel
    (trueFaceProjectionIndex Γ C o f d)
  intro t
  change actualNativeArc Γ C o f hcompact hmodel (trueFaceProjectionIndex Γ C o f d)
      (frontierParameter Γ C o hInv hc f hcompact hmodel e t) =
    actualNativeArc Γ C o f hcompact hmodel (trueFaceProjectionIndex Γ C o f d)
      (frontierParameter Γ C o hInv hc f hcompact hmodel d
        (deckFaceParameter Γ C o f hcompact hmodel hInv e d z hz γ hw t))
  rw [← hidx, frontierParameter_spec, hidx, frontierParameter_spec,
    deckFaceParameter_projection]

/-- The true cyclic start and finish parameters, before quotienting their endpoint values. -/
def cyclicStartParameter (i : Fin (affineVertices f).card) : I :=
  turn (cyclicNativeReverse f hcompact (klein o) hcenter i) 0

def cyclicFinishParameter (i : Fin (affineVertices f).card) : I :=
  turn (cyclicNativeReverse f hcompact (klein o) hcenter i) 1

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
lemma cyclicStartParameter_klein (i : Fin (affineVertices f).card) :
    klein (nativeFaceArc Γ C o f hcompact hmodel
      (cyclicTrueFace f hcompact (klein o) hcenter i)
      (cyclicStartParameter o f hcompact hcenter i)) =
    orderedAffineVertex f (klein o) hcenter i := by
  have he := (cyclicNativeReverse_endpoints f hcompact (klein o) hcenter i).1
  cases hr : cyclicNativeReverse f hcompact (klein o) hcenter i <;>
    simpa [cyclicStartParameter, turn, hr, klein_nativeFaceArc] using he

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
lemma cyclicFinishParameter_klein (i : Fin (affineVertices f).card) :
    klein (nativeFaceArc Γ C o f hcompact hmodel
      (cyclicTrueFace f hcompact (klein o) hcenter i)
      (cyclicFinishParameter o f hcompact hcenter i)) =
    orderedAffineVertex f (klein o) hcenter (finRotate (affineVertices f).card i) := by
  have he := (cyclicNativeReverse_endpoints f hcompact (klein o) hcenter i).2
  cases hr : cyclicNativeReverse f hcompact (klein o) hcenter i <;>
    simpa [cyclicFinishParameter, turn, hr, klein_nativeFaceArc] using he

include hInv hmodel in
omit [DiscreteTopology Γ] in
/-- Genuine interval coordinates swap the cyclic endpoints upstairs. -/
lemma cyclic_deck_parameter_endpoints_reverse
    (i j : Fin (affineVertices f).card) (z : ℍ)
    (hz : klein z ∈ faceOpen f hcompact (cyclicTrueFace f hcompact (klein o) hcenter i))
    (γ : Γ) (hγ : γ ≠ 1)
    (hw : klein (γ • z) ∈
      faceOpen f hcompact (cyclicTrueFace f hcompact (klein o) hcenter j)) :
    let φ := deckFaceParameter Γ C o f hcompact hmodel hInv
      (cyclicTrueFace f hcompact (klein o) hcenter i)
      (cyclicTrueFace f hcompact (klein o) hcenter j) z hz γ hw
    φ (cyclicStartParameter o f hcompact hcenter i) =
        cyclicFinishParameter o f hcompact hcenter j ∧
      φ (cyclicFinishParameter o f hcompact hcenter i) =
        cyclicStartParameter o f hcompact hcenter j := by
  have hreverse := cyclic_deck_endpoints_reverse Γ C o hInv f hcompact hmodel hcenter
    i j z hz γ hγ hw
  let e := cyclicTrueFace f hcompact (klein o) hcenter i
  let d := cyclicTrueFace f hcompact (klein o) hcenter j
  let φ := deckFaceParameter Γ C o f hcompact hmodel hInv e d z hz γ hw
  have hmap (t : I) :
      klein (nativeFaceArc Γ C o f hcompact hmodel d (φ t)) =
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℝ)))
        (klein (nativeFaceArc Γ C o f hcompact hmodel e t)) := by
    have h := congrArg klein
      (deckFaceParameter_arc Γ C o f hcompact hmodel hInv e d z hz γ hw t)
    have hact : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℝ)))
        (klein (nativeFaceArc Γ C o f hcompact hmodel e t)) =
        klein (γ • (nativeFaceArc Γ C o f hcompact hmodel e t).val) :=
      kleinAction_klein _ _
    exact h.trans hact.symm
  constructor
  · apply nativeFaceArc_injective Γ C o f hcompact hmodel d
    apply Subtype.ext
    apply klein_injective
    rw [hmap, cyclicStartParameter_klein, cyclicFinishParameter_klein]
    exact hreverse.1
  · apply nativeFaceArc_injective Γ C o f hcompact hmodel d
    apply Subtype.ext
    apply klein_injective
    rw [hmap, cyclicFinishParameter_klein, cyclicStartParameter_klein]
    exact hreverse.2

include hInv hc hmodel in
omit [DiscreteTopology Γ] in
/-- The same projected edge receives opposite cyclic darts from its two deck lifts.
The conclusion keeps both dart labels even when the projected endpoints coincide. -/
theorem cyclic_projected_dart_swap_of_deck
    (i j : Fin (affineVertices f).card) (z : ℍ)
    (hz : klein z ∈ faceOpen f hcompact (cyclicTrueFace f hcompact (klein o) hcenter i))
    (γ : Γ) (hγ : γ ≠ 1)
    (hw : klein (γ • z) ∈
      faceOpen f hcompact (cyclicTrueFace f hcompact (klein o) hcenter j))
    (hidx : trueFaceProjectionIndex Γ C o f (cyclicTrueFace f hcompact (klein o) hcenter i) =
      trueFaceProjectionIndex Γ C o f (cyclicTrueFace f hcompact (klein o) hcenter j)) :
    let e := cyclicTrueFaceEquiv f hcompact (klein o) hcenter
    let r := cyclicNativeReverse f hcompact (klein o) hcenter
    let edge := trueFaceProjectionIndex Γ C o f
    let rev := frontierReverse Γ C o hInv hc f hcompact hmodel
    signedDartMap edge rev (cycleStartDart e r i) =
        signedDartMap edge rev (cycleFinishDart e r j) ∧
      signedDartMap edge rev (cycleFinishDart e r i) =
        signedDartMap edge rev (cycleStartDart e r j) := by
  let E := cyclicTrueFace f hcompact (klein o) hcenter i
  let D := cyclicTrueFace f hcompact (klein o) hcenter j
  have hfull := frontierParameter_deck Γ C o hInv hc f hcompact hmodel
    E D z hz γ hw hidx
  have hreverse := cyclic_deck_parameter_endpoints_reverse Γ C o hInv f hcompact hmodel
    hcenter i j z hz γ hγ hw
  have h₀ := congrFun hfull (cyclicStartParameter o f hcompact hcenter i)
  have h₁ := congrFun hfull (cyclicFinishParameter o f hcompact hcenter i)
  simp only [Homeomorph.trans_apply] at h₀ h₁
  rw [hreverse.1] at h₀
  rw [hreverse.2] at h₁
  have hE := frontierParameter_endpoints Γ C o hInv hc f hcompact hmodel E
  have hD := frontierParameter_endpoints Γ C o hInv hc f hcompact hmodel D
  change
    (trueFaceProjectionIndex Γ C o f E,
      if frontierReverse Γ C o hInv hc f hcompact hmodel E then
        if (if cyclicNativeReverse f hcompact (klein o) hcenter i then 1 else 0 : Fin 2) = 0
          then 1 else 0
      else if cyclicNativeReverse f hcompact (klein o) hcenter i then 1 else 0) =
      (trueFaceProjectionIndex Γ C o f D,
      if frontierReverse Γ C o hInv hc f hcompact hmodel D then
        if (if cyclicNativeReverse f hcompact (klein o) hcenter j then 0 else 1 : Fin 2) = 0
          then 1 else 0
      else if cyclicNativeReverse f hcompact (klein o) hcenter j then 0 else 1) ∧ _
  cases hi : cyclicNativeReverse f hcompact (klein o) hcenter i <;>
    cases hj : cyclicNativeReverse f hcompact (klein o) hcenter j <;>
    cases he : frontierReverse Γ C o hInv hc f hcompact hmodel E <;>
    cases hd : frontierReverse Γ C o hInv hc f hcompact hmodel D <;>
    simp_all [cyclicStartParameter, cyclicFinishParameter, turn,
      signedDartMap, cycleStartDart, cycleFinishDart, cyclicTrueFaceEquiv, E, D]

include hInv hc hmodel in
omit [DiscreteTopology Γ] in
/-- Distinct actual source faces over the same original edge supply their own deck lift. -/
theorem cyclic_projected_dart_swap
    (i j : Fin (affineVertices f).card) (hij : i ≠ j)
    (hidx : trueFaceProjectionIndex Γ C o f (cyclicTrueFace f hcompact (klein o) hcenter i) =
      trueFaceProjectionIndex Γ C o f (cyclicTrueFace f hcompact (klein o) hcenter j)) :
    let e := cyclicTrueFaceEquiv f hcompact (klein o) hcenter
    let r := cyclicNativeReverse f hcompact (klein o) hcenter
    let edge := trueFaceProjectionIndex Γ C o f
    let rev := frontierReverse Γ C o hInv hc f hcompact hmodel
    signedDartMap edge rev (cycleStartDart e r i) =
        signedDartMap edge rev (cycleFinishDart e r j) ∧
      signedDartMap edge rev (cycleFinishDart e r i) =
        signedDartMap edge rev (cycleStartDart e r j) := by
  let E := cyclicTrueFace f hcompact (klein o) hcenter i
  let D := cyclicTrueFace f hcompact (klein o) hcenter j
  have hED : E ≠ D := fun h => hij ((cyclicTrueFaceEquiv f hcompact (klein o) hcenter).injective h)
  let t : I := ⟨1 / 2, by constructor <;> norm_num⟩
  let z := nativeFaceArc Γ C o f hcompact hmodel E t
  have hz : klein z ∈ faceOpen f hcompact E :=
    nativeFaceArc_open Γ C o f hcompact hmodel E t (by constructor <;> norm_num [t])
  have hfaces : projectedFace Γ C o f D = projectedFace Γ C o f E :=
    congrArg Subtype.val hidx.symm
  obtain ⟨w, ⟨hp, hw⟩, _⟩ :=
    projected_face_unique_preimage Γ C o hInv hc f hcompact hmodel E D z hz hfaces
  obtain ⟨γ, hγ⟩ := (OrbitSurface.projection_eq_iff Γ z w).mp (congrArg Subtype.val hp.symm)
  have hwd : klein (γ • z.val) ∈ faceOpen f hcompact D := by simpa only [hγ] using hw
  have hγne : γ ≠ 1 := by
    intro he
    rw [he, one_smul] at hwd
    exact (faceOpen_disjoint f hcompact E D hED).le_bot ⟨hz, hwd⟩
  exact cyclic_projected_dart_swap_of_deck Γ C o hInv hc f hcompact hmodel hcenter
    i j z hz γ hγne hwd hidx

end WP.Geometry.HyperbolicModel.ConvexDomain

namespace WP.Topology.RationalNativeGraph

lemma existsUnique_other_same_fiber {A B : Type} (q : A → B)
    (hcard : ∀ b, Nat.card {a // q a = b} = 2) (a : A) :
    ∃! b, q b = q a ∧ b ≠ a := by
  let x : {b // q b = q a} := ⟨a, rfl⟩
  obtain ⟨y, hy, hu⟩ := (Nat.card_eq_two_iff' x).mp (hcard (q a))
  refine ⟨y.val, ⟨y.property, fun h => hy (Subtype.ext h)⟩, ?_⟩
  intro b hb
  exact congrArg Subtype.val (hu ⟨b, hb.1⟩ (fun h => hb.2 (congrArg Subtype.val h)))

/-- The unique other actual source in a proved two-element fiber. -/
def twoFiberMate {A B : Type} (q : A → B)
    (hcard : ∀ b, Nat.card {a // q a = b} = 2) (a : A) : A :=
  (existsUnique_other_same_fiber q hcard a).choose

lemma twoFiberMate_spec {A B : Type} (q : A → B)
    (hcard : ∀ b, Nat.card {a // q a = b} = 2) (a : A) :
    q (twoFiberMate q hcard a) = q a ∧ twoFiberMate q hcard a ≠ a :=
  (existsUnique_other_same_fiber q hcard a).choose_spec.1

lemma twoFiberMate_unique {A B : Type} (q : A → B)
    (hcard : ∀ b, Nat.card {a // q a = b} = 2) (a b : A)
    (hb : q b = q a ∧ b ≠ a) : b = twoFiberMate q hcard a :=
  (existsUnique_other_same_fiber q hcard a).choose_spec.2 b hb

lemma twoFiberMate_involutive {A B : Type} (q : A → B)
    (hcard : ∀ b, Nat.card {a // q a = b} = 2) : Function.Involutive (twoFiberMate q hcard) := by
  intro a
  exact (twoFiberMate_unique q hcard (twoFiberMate q hcard a) a
    ⟨(twoFiberMate_spec q hcard a).1.symm, (twoFiberMate_spec q hcard a).2.symm⟩).symm

/-- A genuine source permutation cancels the two signed dart sums. -/
lemma cyclePushforward_eq_zero_of_pairing {J J' : Type} [Finite J] {n : ℕ}
    (e : Fin n ≃ J) (r : Fin n → Bool) (edgeMap : J → J') (reverse : J → Bool)
    (mate : Fin n ≃ Fin n)
    (hswap : ∀ i, signedDartMap edgeMap reverse (cycleStartDart e r i) =
      signedDartMap edgeMap reverse (cycleFinishDart e r (mate i))) :
    RationalHomology.finitePushforward (J × Fin 2) (J' × Fin 2) (signedDartMap edgeMap reverse)
      (cycleMorphism e r 1) = 0 := by
  classical
  have he : cycleMorphism e r ≫ ModuleCat.ofHom
      (RationalHomology.finitePushforward (J × Fin 2) (J' × Fin 2)
        (signedDartMap edgeMap reverse)) =
      ∑ i : Fin n,
        (ModuleCat.ofHom (RationalHomology.coordinateSingle _
          (signedDartMap edgeMap reverse (cycleStartDart e r i))) -
        ModuleCat.ofHom (RationalHomology.coordinateSingle _
          (signedDartMap edgeMap reverse (cycleFinishDart e r i)))) := by
    simp only [cycleMorphism, Preadditive.sum_comp, Preadditive.sub_comp,
      ← ModuleCat.ofHom_comp, RationalHomology.finitePushforward_single]
  have hsum : (∑ i : Fin n, ModuleCat.ofHom (RationalHomology.coordinateSingle _
      (signedDartMap edgeMap reverse (cycleStartDart e r i)))) =
      ∑ i : Fin n, ModuleCat.ofHom (RationalHomology.coordinateSingle _
        (signedDartMap edgeMap reverse (cycleFinishDart e r i))) := by
    calc
      _ = ∑ i : Fin n, ModuleCat.ofHom (RationalHomology.coordinateSingle _
          (signedDartMap edgeMap reverse (cycleFinishDart e r (mate i)))) := by
            congr 1
            funext i
            rw [hswap]
      _ = _ := Equiv.sum_comp mate (fun i => ModuleCat.ofHom
        (RationalHomology.coordinateSingle (J' × Fin 2)
          (signedDartMap edgeMap reverse (cycleFinishDart e r i))))
  rw [Finset.sum_sub_distrib, hsum, sub_self] at he
  have hv := congrArg (fun k => k (1 : ℚ)) he
  exact hv

end WP.Topology.RationalNativeGraph

namespace WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces
open WP.Topology.RationalNativeGraph WP.Topology

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (C : Set ℍ) (o : ℍ) (hInv : Invariant Γ C) (hc : IsClosed C)
variable (hconv : GeodesicallyConvex C) (ho : o ∈ interior C)
variable (hgeo : LocallyGeodesicBoundary C)
variable {ι : Type*} [Fintype ι] (f : ι → ℂ →ᴬ[ℝ] ℝ)
variable (hcompact : IsCompact (affineRegion f))
variable (hmodel : klein '' fundamentalDomain Γ C o = affineRegion f)
variable (hcenter : klein o ∈ interior (affineRegion f))

include hInv hc hconv ho hgeo hmodel in
/-- Every actual projected edge has exactly two cyclic source faces
when physical boundary is empty. -/
lemma closed_cyclic_face_fiber_card_two (hB : boundary Γ C = ∅)
    (j : ProjectedFace Γ C o f) :
    Nat.card {i : Fin (affineVertices f).card //
      trueFaceProjectionIndex Γ C o f (cyclicTrueFace f hcompact (klein o) hcenter i) = j} = 2 := by
  have hn : ¬ j.val ⊆ boundary Γ C := by
    intro h
    have hj : actualNativeArc Γ C o f hcompact hmodel j 0 ∈ j.val := by
      rw [← actualNativeArc_range Γ C o f hcompact hmodel j]
      exact mem_range_self 0
    have hh := h hj
    rw [hB] at hh
    exact hh
  let e := (cyclicTrueFaceEquiv f hcompact (klein o) hcenter).subtypeEquiv
    (p := fun i => trueFaceProjectionIndex Γ C o f
      (cyclicTrueFace f hcompact (klein o) hcenter i) = j)
    (q := fun d => trueFaceProjectionIndex Γ C o f d = j) (fun _ => Iff.rfl)
  rw [Nat.card_congr e, projected_face_fiber_exact_card Γ C o hInv hc hconv ho hgeo
    f hcompact hmodel, ite_eq_right hn]

include hInv hc hconv ho hgeo hmodel in
/-- The original whole-frontier cycle cancels under the actual signed normalization. -/
theorem closed_frontier_cycle_pushforward_zero (hB : boundary Γ C = ∅) :
    RationalHomology.finitePushforward (TrueFace f × Fin 2) (ProjectedFace Γ C o f × Fin 2)
      (signedDartMap (trueFaceProjectionIndex Γ C o f)
        (frontierReverse Γ C o hInv hc f hcompact hmodel))
      (cycleMorphism (cyclicTrueFaceEquiv f hcompact (klein o) hcenter)
        (cyclicNativeReverse f hcompact (klein o) hcenter) 1) = 0 := by
  let q := fun i : Fin (affineVertices f).card =>
    trueFaceProjectionIndex Γ C o f (cyclicTrueFace f hcompact (klein o) hcenter i)
  have hcard (j) : Nat.card {i // q i = j} = 2 :=
    closed_cyclic_face_fiber_card_two Γ C o hInv hc hconv ho hgeo
      f hcompact hmodel hcenter hB j
  let mate := (twoFiberMate_involutive q hcard).toPerm (twoFiberMate q hcard)
  apply cyclePushforward_eq_zero_of_pairing _ _ _ _ mate
  intro i
  have hi := twoFiberMate_spec q hcard i
  exact (cyclic_projected_dart_swap Γ C o hInv hc f hcompact hmodel hcenter
    i (mate i) hi.2.symm hi.1.symm).1

local instance : TopologicalSpace (TrueFace f) := ⊥
local instance : DiscreteTopology (TrueFace f) := ⟨rfl⟩
local instance : TopologicalSpace (ProjectedFace Γ C o f) := ⊥
local instance : DiscreteTopology (ProjectedFace Γ C o f) := ⟨rfl⟩

include hInv hc hconv ho hgeo hmodel in
/-- The actual qK frontier map kills the actual nonzero frontier cycle in the closed case. -/
theorem closed_frontierProjection_cycle_zero (hB : boundary Γ C = ∅) :
    RationalHomology.map (frontierProjection Γ C o f hcompact hmodel hInv hc) 1
      (actualFrontierCycle Γ C o f hcompact hmodel (klein o) hcenter) = 0 := by
  apply deltaCoordinates_injective (actualBoundaryGraph Γ C o hInv hc f hcompact hmodel)
  rw [map_zero, frontierProjection_homology_eq]
  change deltaCoordinates (actualBoundaryGraph Γ C o hInv hc f hcompact hmodel)
    (RationalHomology.map (normalizedMap
      (upstairsFrontierGraph Γ C o f hcompact hmodel)
      (actualBoundaryGraph Γ C o hInv hc f hcompact hmodel)
      (frontierVertexMap Γ C o f) (trueFaceProjectionIndex Γ C o f)
      (frontierReverse Γ C o hInv hc f hcompact hmodel)
      (frontier_start_compat Γ C o hInv hc f hcompact hmodel)
      (frontier_finish_compat Γ C o hInv hc f hcompact hmodel)) 1
      (actualFrontierCycle Γ C o f hcompact hmodel (klein o) hcenter)) = 0
  rw [normalizedMap_deltaCoordinates, actualFrontierCycle_delta]
  exact closed_frontier_cycle_pushforward_zero Γ C o hInv hc hconv ho hgeo
    f hcompact hmodel hcenter hB

end WP.Geometry.HyperbolicModel.ConvexDomain
