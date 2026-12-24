import Papers.WP.Proof.Local.DisjointCarriers.ReferencePantsGraphAxes
import Papers.WP.Proof.Local.FullWordCut.AxisSets
import Papers.WP.Proof.Local.ParabolicCut.CutRepresentatives
import Papers.WP.Proof.Geometry.HyperbolicAxisCongruence
import Papers.WP.Proof.Local.SupportConjugation.Axes
import Papers.WP.Proof.Local.T0.CyclicPrimitiveWindowBound

/-! The original positive cuff axes are primitive simple closed geodesics
in the actual prescribed parent, with their original periods. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000
open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers.ReferencePantsGraphFrames

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.WPSource WP.V5.GenuineChildCut WP.V5.Local.FullWordCut
open WP.V5.Local.ParabolicCut (psl_zpow_smul_axis)
open WP.Geometry.HyperbolicModel.FreeLoops (injOn_Ico_of_period_congruence)
open GraphSeam

variable {n r : ℕ} {D : MulticurveCutData n r} {x : PositiveLengths r}
  {R : Fin D.components → CofiniteSurfaceGroup}
  {peripheral : ∀ c, FN.PeripheralSystem (R c).val (D.boundaryCount c)}
  {ρ : ∀ c, BorderedWP.MarkedRepresentation (peripheral c) (D.boundaryLengths x.val c)}
  {τ : Fin r → ℝ}

variable (F : ReferencePantsGraphFrames D x peripheral ρ τ) (q : Fin D.components → PSL2)

local notation "J" => F.nativeAlgebra q
local notation "H" => GraphSeam.generated (F.nativeAlgebra q)
local notation "Q[" e "]" => q (D.edgeVertex (e,1))
local notation "a[" e "]" => prescribedReferenceCuffDeck D x peripheral ρ e 1
local notation "U[" e "]" => Q[e] * a[e] * (Q[e])⁻¹

private theorem placedDeck_unsigned_zpowers (e : Fin r) :
    Subgroup.zpowers (F.placedDeck q (e,1)) = Subgroup.zpowers (U[e]) := by
  have hPower : F.placedDeck q (e,1) = (U[e]) ^ F.sign e 1 :=
    map_zpow (MulAut.conj (Q[e])) (a[e]) (F.sign e 1)
  rcases F.sign_valid e 1 with hs | hs
  · rw [hPower,hs,zpow_one]
  · rw [hPower,hs,zpow_neg_one,Subgroup.zpowers_inv]

private theorem unsigned_mem (e : Fin r) : U[e] ∈ H := by
  apply Subgroup.subset_closure
  left
  refine ⟨D.edgeVertex (e,1), ?_⟩
  exact ⟨a[e],⟨_,rfl⟩,rfl⟩

private theorem unsigned_axis (e : Fin r) :
    axisSet (U[e]) = F.placedAxis q (e,1) := by
  rw [axisSet_conjugate,F.axis_exact e 1]
  rfl

theorem placed_waist_orbit_hit (Γ : SurfaceGroup) (hDeck : Deck Γ = H)
    (hConnect : ∀ a b, ∃ p : Word J a b, p.eval = 1)
    {e f : Fin r} {z y : ℍ} (hz : z ∈ F.placedAxis q (e,1))
    (hy : y ∈ F.placedAxis q (f,1)) (hp : projection Γ z = projection Γ y) : e = f := by
  obtain ⟨g,hg⟩ := (projection_eq_iff Γ z y).mp hp
  exact (F.placed_parent_seam_hit q hConnect (hDeck ▸ g.property) hz (hg.symm ▸ hy)).1

/-- The primitive positive, unit-speed axis on the same original parent
has the specified period and the complete named geometric axis. -/
theorem exists_native_waist_of_parent (Γ : SurfaceGroup) (hDeck : Deck Γ = H)
    (hConnect : ∀ a b, ∃ p : Word J a b, p.eval = 1) (e : Fin r) :
    ∃ a : PSLAxis Γ, a.period = x.val e ∧ (a.deck : PSL2) = U[e] ∧
      range a.axis = F.placedAxis q (e,1) := by
  let v := D.edgeVertex (e,1)
  let i := prescribedCuffSlot D e 1
  have hLen : 0 < D.boundaryLengths x.val v i := by
    change 0 < D.boundaryLengths x.val (D.edgeVertex (e,1)) (prescribedCuffSlot D e 1)
    rw [prescribedCuffSlot_length]
    exact x.property e
  obtain ⟨β,hβ,L,hL,hMove⟩ := (ρ v).property.boundary_axial i hLen
  have hBx : L = x.val e :=
    (psl_period_eq_translationLength (a[e]) β hβ L hL hMove).trans
      (((ρ v).property.boundary_length i hLen).trans (prescribedCuffSlot_length D x e 1))
  let α (t : ℝ) := Q[e] • β t
  have hIso : Isometry α := (isometry_smul ℍ (Q[e])).comp hβ
  have hShift (t : ℝ) : (U[e]) • α t = α (t + L) := by
    simp only [α,mul_smul,inv_smul_smul]
    exact congrArg (fun z : ℍ => Q[e] • z) (hMove t)
  have hRange : range α = F.placedAxis q (e,1) :=
    (axisSet_eq_range (U[e]) α hIso L hL hShift).symm.trans (F.unsigned_axis q e)
  let g : Deck Γ := ⟨U[e],hDeck.symm ▸ F.unsigned_mem q e⟩
  have hNotOne : (g : PSL2) ≠ 1 := axial_ne_one ⟨α,hIso,L,hL,hShift⟩
  have hPrimitive (b : Deck Γ) (m : ℕ) (hm : 2 ≤ m) : b ^ m ≠ g := by
    intro he
    have hEq : (b : PSL2) ^ m = U[e] := congrArg Subtype.val he
    have hComm : Commute (b : PSL2) (U[e]) := hEq ▸ Commute.self_pow (b : PSL2) m
    have hConj : (b : PSL2) * U[e] * (b : PSL2)⁻¹ = U[e] := by
      rw [hComm.eq,mul_inv_cancel_right]
    have hMem : α 0 ∈ F.placedAxis q (e,1) := hRange ▸ mem_range_self 0
    have hBack : (b : PSL2) • α 0 ∈ F.placedAxis q (e,1) := by
      rw [← F.unsigned_axis q e, ← hConj, axisSet_conjugate]
      exact mem_image_of_mem _ ((F.unsigned_axis q e).symm ▸ hMem)
    have hStab := (F.placed_parent_seam_hit q hConnect (hDeck ▸ b.property) hMem hBack).2
    rw [F.placedDeck_unsigned_zpowers q e] at hStab
    obtain ⟨k,hk⟩ := hStab
    change (U[e]) ^ k = (b : PSL2) at hk
    have hInfinite : ¬ IsOfFinOrder (U[e]) := by
      rintro hFinite
      obtain ⟨l,hl,heOne⟩ := isOfFinOrder_iff_pow_eq_one.mp hFinite
      have hgOne : g ^ l = 1 := Subtype.ext heOne
      have heq := Γ.property.2 g l hl hgOne
      exact hNotOne (congrArg Subtype.val heq)
    have hInj := injective_zpow_iff_not_isOfFinOrder.mpr hInfinite
    have hkm : k * (m : ℤ) = 1 := hInj (by
      change (U[e]) ^ (k * (m : ℤ)) = (U[e]) ^ (1 : ℤ)
      rw [zpow_mul,zpow_natCast,hk,hEq,zpow_one])
    have hDvd : m ∣ 1 := Int.natCast_dvd_natCast.mp ⟨k, by
      change (1 : ℤ) = (m : ℤ) * k
      rw [mul_comm,hkm]⟩
    have hmOne := Nat.dvd_one.mp hDvd
    omega
  exact ⟨⟨g,α,hIso,L,hL,hShift,hPrimitive⟩,hBx,rfl,hRange⟩

/-- A named original waist lift determines the exact unsigned word of the
placed reference piece, up to the two orientations of the same original axis. -/
theorem original_placed_waist_word_conjugate_or_inverse (Γ : SurfaceGroup)
    (hDeck : Deck Γ = H) (hPaths : ∀ a b, ∃ w : Word J a b, w.eval = 1)
    (e : Fin r) (a : PSLAxis Γ) (d : Deck Γ)
    (hAxis : F.placedAxis q (e, 1) = (fun z : ℍ => (d : PSL2) • z) '' range a.axis) :
    U[e] = (d : PSL2) * (a.deck : PSL2) * (d : PSL2)⁻¹ ∨
      U[e] = (d : PSL2) * (a.deck : PSL2)⁻¹ * (d : PSL2)⁻¹ := by
  let b := WP.V5.Local.SupportConjugation.conjugateAxis Γ d a
  have hRange : range b.axis = F.placedAxis q (e, 1) := by
    change range ((fun z : ℍ => (d : PSL2) • z) ∘ a.axis) = _
    rw [range_comp, hAxis]
  have hAt : b.axis 0 ∈ F.placedAxis q (e, 1) := hRange ▸ mem_range_self 0
  have hMove : (b.deck : PSL2) • b.axis 0 ∈ F.placedAxis q (e, 1) := by
    rw [b.translates]
    exact hRange ▸ mem_range_self _
  have hP := (F.placed_parent_seam_hit q hPaths (hDeck ▸ b.deck.property) hAt hMove).2
  rw [F.placedDeck_unsigned_zpowers q e] at hP
  have hPrimitive : WP.V5.RootedHolonomy.PrimitiveIn (Deck Γ) (b.deck : PSL2) := by
    refine ⟨b.deck.property, axial_ne_one ⟨b.axis, b.isometry, b.period, b.period_pos,
      b.translates⟩, ?_⟩
    intro g hg m hm he
    exact b.primitive ⟨g, hg⟩ m hm (Subtype.ext he)
  rcases WP.V5.RootedHolonomy.primitive_eq_generator_or_inverse (Deck Γ)
    (hDeck.symm ▸ F.unsigned_mem q e) hPrimitive hP with h | h
  · exact Or.inl h.symm
  · right
    have he : U[e] = (b.deck : PSL2)⁻¹ := by rw [h, inv_inv]
    rw [he]
    change ((d : PSL2) * (a.deck : PSL2) * (d : PSL2)⁻¹)⁻¹ =
      (d : PSL2) * (a.deck : PSL2)⁻¹ * (d : PSL2)⁻¹
    group

/-- The original twist identifies both half-sides in the mother surface
and preserves exactly the whole named projected trace. -/
theorem projected_placed_axis_sides_eq (Γ : SurfaceGroup) (hDeck : Deck Γ = H) (e : Fin r) :
    projection Γ '' F.placedAxis q (e,0) = projection Γ '' F.placedAxis q (e,1) := by
  have hMem : F.forward q e ∈ H := by
    apply Subgroup.subset_closure
    right
    exact ⟨(e,1),by change F.directed q (e,1) = _; rfl⟩
  let g : Deck Γ := ⟨F.forward q e,hDeck.symm ▸ hMem⟩
  let z₀ (t : ℝ) := q (D.edgeVertex (e,0)) •
    WP.Geometry.HyperbolicModel.Axial.conjugateAxis (F.frame e 0) t
  let z₁ (t : ℝ) := q (D.edgeVertex (e,1)) •
    WP.Geometry.HyperbolicModel.Axial.conjugateAxis (F.frame e 1) t
  have hMove (t : ℝ) : (g : PSL2) • z₀ t = z₁ (τ e-t) := by
    change F.forward q e • z₀ t = _
    simp only [forward,z₀,z₁,mul_smul,inv_smul_smul,F.twist]
  have he (t : ℝ) : projection Γ (z₀ t) = projection Γ (z₁ (τ e-t)) :=
    (projection_eq_iff Γ _ _).mpr ⟨g,hMove t⟩
  ext p
  constructor
  · rintro ⟨_,⟨_,⟨t,rfl⟩,rfl⟩,rfl⟩
    exact ⟨z₁ (τ e-t),⟨_,⟨τ e-t,rfl⟩,rfl⟩,(he t).symm⟩
  · rintro ⟨_,⟨_,⟨t,rfl⟩,rfl⟩,rfl⟩
    refine ⟨z₀ (τ e-t),⟨_,⟨τ e-t,rfl⟩,rfl⟩,?_⟩
    change projection Γ (z₀ (τ e-t)) = projection Γ (z₁ t)
    simpa only [sub_sub_cancel] using he (τ e-t)

/-- The entire finite original seam family is jointly realized on this
parent. Its projected traces are simple, disjoint, and have the exact
prescribed positive lengths. -/
theorem exists_native_waists_of_parent (Γ : SurfaceGroup) (hDeck : Deck Γ = H)
    (hConnect : ∀ a b, ∃ p : Word J a b, p.eval = 1) :
    ∃ a : Fin r → PSLAxis Γ,
      (∀ e, (a e).period = x.val e ∧ range (a e).axis = F.placedAxis q (e,1) ∧
        InjOn (fun t => projection Γ ((a e).axis t)) (Ico 0 (a e).period)) ∧
      Pairwise fun e f => Disjoint (pslAxisTrace Γ (a e)) (pslAxisTrace Γ (a f)) := by
  classical
  choose a ha using F.exists_native_waist_of_parent q Γ hDeck hConnect
  refine ⟨a,?_,?_⟩
  · intro e
    obtain ⟨hPeriod,hGen,hRange⟩ := ha e
    refine ⟨hPeriod,hRange,injOn_Ico_of_period_congruence _ _ (a e).period_pos ?_⟩
    intro s t he
    obtain ⟨g,hg⟩ := (projection_eq_iff Γ _ _).mp he
    have hS : (a e).axis s ∈ F.placedAxis q (e,1) := hRange ▸ mem_range_self s
    have hT : (g : PSL2) • (a e).axis s ∈ F.placedAxis q (e,1) :=
      hg.symm ▸ (hRange ▸ mem_range_self t)
    have hZ := (F.placed_parent_seam_hit q hConnect (hDeck ▸ g.property) hS hT).2
    rw [F.placedDeck_unsigned_zpowers q e, ← hGen] at hZ
    obtain ⟨k,hk⟩ := hZ
    change ((a e).deck : PSL2) ^ k = (g : PSL2) at hk
    refine ⟨k,(a e).isometry.injective ?_⟩
    rw [← psl_zpow_smul_axis _ _ _ (a e).translates,hk]
    exact hg.symm
  · intro e f hef
    refine Set.disjoint_left.mpr ?_
    intro y hY hZ
    obtain ⟨z,hz,rfl⟩ := hY
    obtain ⟨w,hw,hp⟩ := hZ
    exact hef (F.placed_waist_orbit_hit q Γ hDeck hConnect
      ((ha e).2.2 ▸ hz) ((ha f).2.2 ▸ hw) hp.symm)

end WP.V5.Stage1.DisjointCarriers.ReferencePantsGraphFrames
