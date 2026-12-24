import Math.Analysis.RelativeSmoothPolygonArc
import Mathlib.Algebra.Order.ToIntervalMod
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicFermiEarMotion
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicFermiRailEscape
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicFermiRoundedArc
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicJointMotion
import Papers.WP.Proof.Topology.PlanarRegularRailReturn

/-! Strict relative rail escape of original regular lifted arcs and finite crossing descent. -/

section

/-! Realize a relatively supported C1 perturbation in the physical
Fermi chart using the original cut and covering motion. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000

open Function Set
open scoped ContDiff MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain

namespace WP.Spectral.RelativeGeodesic

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {C : Set ℍ}

/-- The prescribed rounded input need only satisfy an actual C1 bound
in its own Fermi chart. The support and original lifted parameter are
the ones used by the old cut. -/
theorem exists_actual_cut_motion_to_C1_close_fermi_chart_arc
    (V : Set ℍ) (hV : IsOpen V) (hInj : InjOn (OrbitSurface.projection Γ) V)
    (hInside : OrbitSurface.projection Γ '' V ⊆ interior (imageDomain Γ C))
    (frame : SL(2, ℝ)) (q : ℝ → ℍ) (hq : ContDiff ℝ ∞ (fun t => (q t : ℂ))) {a b : ℝ}
    (hSimple : InjOn q (Icc a b))
    (hReg : ∀ t ∈ Icc a b, deriv (fun s => (q s : ℂ)) t ≠ 0)
    (hQ : q '' Icc a b ⊆ V)
    (fixed : Set ℍ) (hFixed : Disjoint (OrbitSurface.projection Γ '' fixed) (OrbitSurface.projection Γ '' V)) :
    let e := originalFermiSecantChart frame
    ∃ η > (0 : ℝ), ∀ g : ℝ → ℂ, ContDiff ℝ ∞ g →
      EqOn g (e ∘ q) (Icc a b)ᶜ →
      (∀ x ∈ Icc a b, ‖g x - e (q x)‖ ≤ η ∧ ‖deriv g x - deriv (e ∘ q) x‖ ≤ η) →
      ∃ A : CompactCutIsotopy Γ C,
        (∀ t x, x ∉ OrbitSurface.projection Γ '' V → A.map t x = x) ∧
        (∀ x ∈ Icc a b, A.coverLift (1,q x) = e.symm (g x)) ∧
        ∀ (t : unitInterval) z, z ∈ fixed → A.coverLift (t,z) = z := by
  obtain ⟨ε,hε,hMotion⟩ := exists_actual_compact_cut_motion_of_C1_close_arc
    V hV hInj hInside q hq hSimple hReg hQ fixed hFixed
  let e := originalFermiSecantChart frame
  let u := e ∘ q
  let E (z : ℂ) := (e.symm z : ℂ)
  have heq : ContDiff ℝ ∞ u := originalFermiSecantChart_contDiff_curve frame q hq
  have heInv : ContDiff ℝ ∞ E := originalFermiSecantChart_contDiff_inverse frame
  have hEU : E ∘ u = fun x => (q x : ℂ) := by funext x; simp [E,u]
  obtain ⟨η,hη,hEst⟩ := exists_small_chart_error_of_C1_close E u heq
    univ isOpen_univ (fun z _ => heInv.contDiffAt (x := z)) (subset_univ _) hε
  refine ⟨η,hη,?_⟩
  intro g hg hOut hNear
  let σ (x : ℝ) := e.symm (g x)
  have hσSmooth : ContDiff ℝ ∞ (fun x => (σ x : ℂ)) := heInv.comp hg
  have hσOut : EqOn σ q (Icc a b)ᶜ := by
    intro x hx
    dsimp only [σ]
    have he : g x = u x := hOut hx
    rw [he]
    exact e.symm_apply_apply _
  obtain ⟨_,_,hBound⟩ := hEst g hg hOut hNear
  have hNorm (x : ℝ) :
      ‖(σ x : ℂ)-(q x : ℂ)‖ ≤ ε ∧
        ‖deriv (fun t => (σ t : ℂ)) x - deriv (fun t => (q t : ℂ)) x‖ ≤ ε := by
    have he : (fun y => E (g y)-E (u y)) = (fun y => (σ y : ℂ)) - fun y => (q y : ℂ) := by
      funext y
      change E (g y) - (E ∘ u) y = _
      rw [hEU]
      rfl
    have h := hBound x
    change ‖(fun y => E (g y)-E (u y)) x‖ ≤ ε ∧
      ‖deriv (fun y => E (g y)-E (u y)) x‖ ≤ ε at h
    rw [he] at h
    have hDeriv :=
      (HasDerivAt.sub (hσSmooth.differentiable (by simp) x).hasDerivAt
        (hq.differentiable (by simp) x).hasDerivAt).deriv
    rw [hDeriv] at h
    exact h
  exact hMotion σ hσSmooth hσOut (fun x _ => hNorm x)


end WP.Spectral.RelativeGeodesic

end

section

/-! The exact original smooth lifted return can follow the strict Fermi
rail escape, by relative C1 preparation and the common rounded track. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

open Function Set
open scoped ContDiff MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain

namespace WP.Spectral.RelativeGeodesic

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {C : Set ℍ}

/-- Move the literal original regular lifted arc to the strict other
side of its physical Fermi rail, with the same original real parameter.
The motion preserves the protected lifts and the terminal arc has the
original outer germs. -/
theorem exists_actual_cut_motion_of_regular_fermi_return_with_margins
    (V : Set ℍ) (hV : IsOpen V) (hInj : InjOn (OrbitSurface.projection Γ) V)
    (hInside : OrbitSurface.projection Γ '' V ⊆ interior (imageDomain Γ C))
    (frame : SL(2, ℝ)) (q : ℝ → ℍ) (hq : ContDiff ℝ ∞ (fun x => (q x : ℂ))) {a u v b : ℝ}
    (hau : a<u) (huv : u<v) (hvb : v<b)
    (hSimple : InjOn q (Icc a b))
    (hReg : ∀ x ∈ Icc a b, deriv (fun y => (q y : ℂ)) x ≠ 0)
    (hQ : q '' Icc a b ⊆ V)
    (fixed : Set ℍ) (hFixed : Disjoint (OrbitSurface.projection Γ '' fixed) (OrbitSurface.projection Γ '' V))
    (L : ℂ →L[ℝ] ℝ) (hL : Surjective L) (r : ℝ) :
    let e := originalFermiSecantChart frame
    let f := e ∘ q
    let U := e '' V
    L (f u)=r → L (f v)=r →
    (∀ x ∈ Ioo u v, r<L (f x)) →
    (∀ x ∈ Icc a b, x ∉ Icc u v → L (f x)<r) →
    segment ℝ (f v) (f u) ⊆ U →
    IsPreconnected (complexToPolygonPlane '' U)ᶜ →
    ¬ Bornology.IsBounded (complexToPolygonPlane '' U)ᶜ →
    ∃ (A : CompactCutIsotopy Γ C) (G : ℝ×ℝ → ℂ), ContDiff ℝ ∞ G ∧
      (∀ s x, x ∉ Ioo a b → G (s,x)=f x) ∧
      (∀ s : unitInterval, InjOn (fun x => G (s.val,x)) (Icc a b) ∧
        MapsTo (fun x => G (s.val,x)) (Icc a b) U ∧
        ∀ x ∈ Icc a b, deriv (fun y => G (s.val,y)) x≠0) ∧
      (∀ x ∈ Icc a b, L (G (1,x))<r) ∧
      (∀ t x, x ∉ OrbitSurface.projection Γ '' V → A.map t x=x) ∧
      (∀ x ∈ Icc a b, A.coverLift (1,q x)=e.symm (G (1,x))) ∧
      ∀ (t : unitInterval) z, z ∈ fixed → A.coverLift (t,z)=z := by
  let e := originalFermiSecantChart frame
  let f := e ∘ q
  let U := e '' V
  let J := Icc a b
  dsimp only
  intro hUrail hVrail hAbove hBelow hChord hExterior hUnbounded
  have hab : a<b := hau.trans (huv.trans hvb)
  have hf : ContDiff ℝ ∞ f := originalFermiSecantChart_contDiff_curve frame q hq
  let φ (z : ℂ) := (e.symm z : ℂ)
  have hφ : ContDiff ℝ ∞ φ := originalFermiSecantChart_contDiff_inverse frame
  have hComp : φ ∘ f = fun x => (q x : ℂ) := by
    funext x
    change ((e.symm (e (q x)) : ℍ) : ℂ) = _
    rw [e.symm_apply_apply]
  have hfReg (x : ℝ) (hx : x∈J) : deriv f x≠0 := by
    intro h
    have hd := ((hφ.differentiable (by simp) (f x)).hasFDerivAt.comp_hasDerivAt x
      ((hf.differentiable (by simp) x).hasDerivAt)).deriv
    rw [hComp,h,map_zero] at hd
    exact hReg x hx hd
  have hfSimple : InjOn f J := fun _ hx _ hy h => hSimple hx hy (e.injective h)
  have hU : IsOpen U := e.isOpenMap _ hV
  have hFIn : f '' J ⊆ U := by
    change (e ∘ q) '' J ⊆ e '' V
    rw [image_comp]
    exact image_mono hQ
  have hAext (x : ℝ) (hx : x∈Icc a ((a+u)/2)) : L (f x)<r := by
    apply hBelow x ⟨hx.1,by linarith [hx.2,huv,hvb]⟩
    exact fun h => (show x<u by linarith [hx.2]).not_ge h.1
  have hBext (x : ℝ) (hx : x∈Icc ((b+v)/2) b) : L (f x)<r := by
    apply hBelow x ⟨by linarith [hx.1,hau,huv],hx.2⟩
    exact fun h => (show v<x by linarith [hx.1]).not_ge h.2
  obtain ⟨ζ,hζ,hMotionA⟩ :=
    exists_actual_cut_motion_to_C1_close_fermi_chart_arc V hV hInj hInside frame q hq
      hSimple hReg hQ fixed hFixed
  obtain ⟨η,hη,hGlue⟩ :=
    exists_relative_smooth_rail_escape_gluing f hf hab hζ (hfReg a ⟨le_rfl,hab.le⟩)
      (hfReg b ⟨hab.le,le_rfl⟩) U hU L r (by linarith) (by linarith) hAext hBext
  obtain ⟨a',b',F,ha',hb',hF,hInitA,hInitB,hNear,hStrict,hSafe,hConstA,hConstB⟩ :=
    exists_smooth_rail_escape_track_of_regular_return f (hf.of_le (by simp)) hau huv hvb hη
      hfSimple hfReg L hL r hUrail hVrail hAbove hBelow U hU hFIn hChord ⟨hExterior,hUnbounded⟩
  obtain ⟨G,hG,hOut,hGC,hGood,hFar⟩ :=
    hGlue a' b' ha' hb' F hF hInitA hInitB hNear hSafe hStrict hConstA hConstB
  let g (x : ℝ) := G (0,x)
  have hg : ContDiff ℝ ∞ g := hG.comp (contDiff_const.prodMk contDiff_id)
  have hOutside (s : ℝ) (x : ℝ) (hx : x∉Icc a b) : G (s,x)=f x :=
    hOut s x (fun h => hx (Ioo_subset_Icc_self h))
  obtain ⟨A,hAFix,hA,hKeepA⟩ := hMotionA g hg (fun x hx => hOutside 0 x hx) hGC
  obtain ⟨B,hBFix,hB,hKeepB⟩ :=
    exists_actual_cut_motion_of_smooth_fermi_plane_arc_family V hV hInj hInside frame G hG
      (fun s => (hGood s).1) (fun s => (hGood s).2.2) (fun s => (hGood s).2.1)
      (fun s x hx => (hOutside s.val x hx).trans (hOutside 0 x hx).symm) fixed hFixed
  refine ⟨A.followedBy B,G,hG,hOut,hGood,hFar,?_,?_,?_⟩
  · intro s x hx
    change B.map s (A.map s x)=x
    rw [hAFix s x hx,hBFix s x hx]
  · intro x hx
    rw [A.coverLift_followedBy,hA x hx,hB x hx]
  · intro t z hz
    rw [A.coverLift_followedBy,hKeepA t z hz,hKeepB t z hz]


end WP.Spectral.RelativeGeodesic

end

section

/-! Iteration of actual local crossing removal with exact lifts and
common already-placed curves kept fixed at all stages. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000

open Function Set
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel

namespace WP.Spectral.RelativeGeodesic

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {C : Set ℍ}

/-- The successful local motion can be repeated on the actual lifted
contour until the given original physical rail is avoided. The motion
is a finite joint compactly supported cut motion, with the same
prescribed fixed lifts and the same original deck parameter. -/
theorem exists_actual_cutfamily_motion_of_fermi_crossing_descent
    (rail : Set (OrbitSurface Γ)) (γ : Γ) (fixed : Set ℍ)
    (Good : (ℝ → ℍ) → Prop) (q : ℝ → ℍ) (hQ : Good q)
    (hDeck : ∀ x, q (x+1) = γ • q x) :
    let π := OrbitSurface.projection Γ
    let Cross (q : ℝ → ℍ) := Ico (0 : ℝ) 1 ∩ (π ∘ q) ⁻¹' rail
    (Cross q).Finite →
    (∀ p : ℝ → ℍ, Good p → (∀ x, p (x+1) = γ • p x) →
      (Cross p).Finite → (Cross p).Nonempty →
      ∃ (A : CompactCutIsotopy Γ C) (p' : ℝ → ℍ), Good p' ∧
        (∀ x : ℝ, A.coverLift (1,p x) = p' x) ∧
        (∀ (t : unitInterval) z, z ∈ fixed → A.coverLift (t,z) = z) ∧
        (Cross p').Finite ∧ (Cross p').ncard+2 = (Cross p).ncard) →
    ∃ (A : CompactCutIsotopy Γ C) (p : ℝ → ℍ), Good p ∧
      (∀ x : ℝ, A.coverLift (1,q x) = p x) ∧
      (∀ (t : unitInterval) z, z ∈ fixed → A.coverLift (t,z) = z) ∧
      (∀ x, p (x+1) = γ • p x) ∧ Disjoint (range (π ∘ p)) rail := by
  let π := OrbitSurface.projection Γ
  let Cross (q : ℝ → ℍ) := Ico (0 : ℝ) 1 ∩ (π ∘ q) ⁻¹' rail
  dsimp only
  intro hFin hStep
  suffices H : ∀ n (p : ℝ → ℍ), (Cross p).ncard = n → Good p →
      (∀ x, p (x+1) = γ • p x) → (Cross p).Finite →
      ∃ (A : CompactCutIsotopy Γ C) (p' : ℝ → ℍ), Good p' ∧
        (∀ x : ℝ, A.coverLift (1,p x) = p' x) ∧
        (∀ (t : unitInterval) z, z ∈ fixed → A.coverLift (t,z) = z) ∧
        (∀ x, p' (x+1) = γ • p' x) ∧ Disjoint (range (π ∘ p')) rail from
    H _ q rfl hQ hDeck hFin
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro p hn hp hPDeck hPFin
    by_cases hNonempty : (Cross p).Nonempty
    · obtain ⟨A,p',hp',hA,hAFixed,hP'Fin,hCount⟩ := hStep p hp hPDeck hPFin hNonempty
      have hP'Deck (x : ℝ) : p' (x+1) = γ • p' x := by
        rw [←hA,←hA,hPDeck,A.coverLift_smul]
      change (Cross p').ncard+2 = (Cross p).ncard at hCount
      have hlt : (Cross p').ncard < n := by omega
      obtain ⟨B,p'',hp'',hB,hBFixed,hP''Deck,hAvoid⟩ :=
        ih (Cross p').ncard hlt p' rfl hp' hP'Deck hP'Fin
      refine ⟨A.followedBy B,p'',hp'',?_,?_,hP''Deck,hAvoid⟩
      · intro x
        rw [A.coverLift_followedBy,hA,hB]
      · intro t z hz
        rw [A.coverLift_followedBy,hAFixed t z hz,hBFixed t z hz]
    let I : CompactCutIsotopy Γ C := CompactCutIsotopy.identity
    have hI (t : unitInterval) (z : ℍ) : I.coverLift (t,z) = z :=
      I.coverLift_eq_self_of_projected_fixed z (fun _ => rfl) t
    refine ⟨I,p,hp,fun x => hI 1 (p x),fun t z _ => hI t z,hPDeck,?_⟩
    apply disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ hx
    have hpPeriodic : Periodic (π ∘ p) 1 := by
      intro y
      change π (p (y+1)) = π (p y)
      rw [hPDeck]
      exact OrbitSurface.projection_smul Γ γ (p y)
    let hOne : (0 : ℝ) < 1 := zero_lt_one
    let y := toIcoMod hOne 0 x
    let k := toIcoDiv hOne 0 x
    have hy : y ∈ Ico (0 : ℝ) 1 := toIcoMod_mem_Ico' hOne x
    have hEq : (π ∘ p) x = (π ∘ p) y := by
      have h := (hpPeriodic.zsmul k) y
      change (π ∘ p) (toIcoMod hOne 0 x + toIcoDiv hOne 0 x • 1) = (π ∘ p) y at h
      rwa [toIcoMod_add_toIcoDiv_zsmul] at h
    have hyRail : (π ∘ p) y ∈ rail := by
      rw [←hEq]
      exact hx
    exact hNonempty ⟨y,hy,hyRail⟩


end WP.Spectral.RelativeGeodesic

end
