import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualFermiOriginalReturn
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualFiniteCyclicMeridianDescent

/-! Repeated exact original outer Fermi shell deletion leaves a single
transverse seam and places the literal lifted period in its open strip. -/

noncomputable section
set_option autoImplicit false
open Function Metric Set Schoenflies
open scoped ContDiff MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain FiniteCut PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.External.ShortLoopStraighteningGeometry WP.Topology.SimpleLoopPrimitive WP.V5.Stage1.FermiCollar
open WP.Topology.PlanarCrosscutClosedCells

namespace WP.Spectral.RelativeGeodesic

private def homeomorph_loop {X : Type*} [TopologicalSpace X] (A : X ≃ₜ X) (f : ClosedLoop X) : ClosedLoop X where
  map := ⟨A ∘ f.map,A.continuous.comp f.map.continuous⟩
  closed := congrArg A f.closed

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "π" => OrbitSurface.projection Γ

include hz in
/-- Native compact cut motion reduces an original outer Fermi shell to
one transverse physical seam. The written lifted period is entirely in
its literal adjacent-meridian strip, with its original deck endpoint. -/
theorem exists_actual_original_outer_fermi_single_seam_motion {ι : Type*} [Finite ι]
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|) (s R : ℝ)
    (f : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple)
    (q : ℝ → ℍ) (hq : ContDiff ℝ ∞ (fun t => (q t : ℂ)))
    (hReg : ∀ t, deriv (fun y => (q y : ℂ)) t ≠ 0)
    (hProj : ∀ t : unitInterval, π (q t.val) = f.map t)
    (hSimple : InjOn (π ∘ q) (Ico (0 : ℝ) 1)) (hDeck : ∀ t, q (t+1) = γ • q t)
    (fixed : ι → ClosedLoop (OrbitSurface Γ)) (hNonNull : ∀ i, basedClass (fixed i) ≠ 1) :
    let P := conjugator γ hγ
    let K := Subgroup.zpowers (γ : SL(2, ℝ))
    let πK := OrbitSurface.projection K
    let p := SubgroupLoops.inclusion K Γ (Subgroup.zpowers_le.mpr γ.property)
    let e := original_fermi_jordan_rendering γ hγ
    let render (u : ℝ → ℍ) (t : ℝ) := (e (πK (u t))).val
    let B (u : ℝ → ℍ) := (fun x : OrbitSurface K => (e x).val) ⁻¹'
      (closedRegion (range (render u)) \ closedBall 0 (Real.exp R))
    let ray (r : ℝ) := πK (P • fermiPoint r s)
    let S (u : ℝ → ℍ) := Ico (0 : ℝ) 1 ∩ (πK ∘ u) ⁻¹' range ray
    let θ (u : ℝ → ℍ) (t : ℝ) := (originalFermiSecantChart P (u t)).re
    let L := translationLength (γ : SL(2, ℝ))
    ∀ V : Set (OrbitSurface K), IsOpen V → InjOn p V → p '' V ⊆ interior (imageDomain Γ C) →
      B q ⊆ V → (∀ i, Disjoint (fixed i).trace (p '' B q)) →
      IsJordanCurve (range (render q)) → (0 : Plane) ∈ inside (range (render q)) → (∀ t, Real.exp R < ‖render q t‖) →
      (∀ (t : ℝ) (n : ℤ), θ q t = s+(n : ℝ)*L → deriv (θ q) t ≠ 0) → (S q).Finite →
      ∃ (M : CompactCutIsotopy Γ C) (w : ℝ → ℍ) (t₀ : ℝ) (n : ℤ),
        (∀ t, w t = M.coverLift (1,q t)) ∧ (∀ t, w (t+1) = γ • w t) ∧
        ContDiff ℝ ∞ (fun t => (w t : ℂ)) ∧ (∀ t, deriv (fun y => (w y : ℂ)) t ≠ 0) ∧
        InjOn (π ∘ w) (Ico (0 : ℝ) 1) ∧
        (∀ i (t : unitInterval) x, π x ∈ (fixed i).trace → M.coverLift (t,x) = x) ∧
        IsJordanCurve (range (render w)) ∧ (0 : Plane) ∈ inside (range (render w)) ∧ (∀ t, Real.exp R < ‖render w t‖) ∧
        B w ⊆ V ∧ (∀ i, Disjoint (fixed i).trace (p '' B w)) ∧
        t₀ ∈ Ico (0 : ℝ) 1 ∧ S w = {t₀} ∧ θ w t₀ = s+(n : ℝ)*L ∧ θ w (t₀+1) = s+(n : ℝ)*L+L ∧
        deriv (θ w) t₀ ≠ 0 ∧ MapsTo (θ w) (Ioo t₀ (t₀+1)) (Ioo (s+(n : ℝ)*L) (s+(n : ℝ)*L+L)) := by
  let P := conjugator γ hγ
  let K := Subgroup.zpowers (γ : SL(2, ℝ))
  let πK := OrbitSurface.projection K
  let p := SubgroupLoops.inclusion K Γ (Subgroup.zpowers_le.mpr γ.property)
  let e := original_fermi_jordan_rendering γ hγ
  let render (u : ℝ → ℍ) (t : ℝ) := (e (πK (u t))).val
  let B (u : ℝ → ℍ) := (fun x : OrbitSurface K => (e x).val) ⁻¹'
    (closedRegion (range (render u)) \ closedBall 0 (Real.exp R))
  let ray (r : ℝ) := πK (P • fermiPoint r s)
  let S (u : ℝ → ℍ) := Ico (0 : ℝ) 1 ∩ (πK ∘ u) ⁻¹' range ray
  let θ (u : ℝ → ℍ) (t : ℝ) := (originalFermiSecantChart P (u t)).re
  let L := translationLength (γ : SL(2, ℝ))
  change ∀ V : Set (OrbitSurface K), IsOpen V → InjOn p V → p '' V ⊆ interior (imageDomain Γ C) → _
  intro V hV hIV hVIn hShell hProtect hJ hOrigin hOuter hTrans hFin
  let A := π ⁻¹' (⋃ i, (fixed i).trace)
  let Good (u : ℝ → ℍ) : Prop :=
    (∃ g : ClosedLoop (OrbitSurface Γ), g.Simple ∧ ∀ t : unitInterval, π (u t.val) = g.map t) ∧
    (∀ t, deriv (fun y => (u y : ℂ)) t ≠ 0) ∧ InjOn (π ∘ u) (Ico (0 : ℝ) 1) ∧
    IsJordanCurve (range (render u)) ∧ (0 : Plane) ∈ inside (range (render u)) ∧ (∀ t, Real.exp R < ‖render u t‖) ∧
    B u ⊆ V ∧ (∀ i, Disjoint (fixed i).trace (p '' B u)) ∧
    (∀ (t : ℝ) (n : ℤ), θ u t = s+(n : ℝ)*L → deriv (θ u) t ≠ 0)
  have hGood : Good q := ⟨⟨f,hf,hProj⟩,hReg,hSimple,hJ,hOrigin,hOuter,hShell,hProtect,hTrans⟩
  have hStep (u : ℝ → ℍ) (hu : Good u) (hSmooth : ContDiff ℝ ∞ (fun t => (u t : ℂ)))
      (huDeck : ∀ t, u (t+1) = γ • u t) (huFin : (S u).Finite) (hTwo : 1 < (S u).ncard) :
      ∃ M : CompactCutIsotopy Γ C,
        let v (t : ℝ) := M.coverLift (1,u t)
        Good v ∧ (S v).Finite ∧ (S v).ncard + 2 = (S u).ncard ∧
        ∀ (t : unitInterval) z, z ∈ A → M.coverLift (t,z) = z := by
    obtain ⟨⟨g,hg,huProj⟩,huReg,huSimple,huJ,huOrigin,huOuter,huShell,huProtect,huTrans⟩ := hu
    obtain ⟨M,v,hMove,_,_,hvReg,hvSimple,hFix,_,hvFin,hvDrop,hvTrans,hvJ,hvOrigin,hvOuter,hvShell,hvProtect⟩ :=
      exists_actual_fermi_cyclic_deletion_retaining_original_outer_shell Δ F z hz
        γ hγ s R g hg u hSmooth huReg huProj huSimple huDeck fixed hNonNull
        V hV hIV hVIn huShell huProtect huJ huOrigin huOuter huTrans huFin hTwo
    let g' := homeomorph_loop (M.map 1) g
    have hg' : g'.Simple := fun x hx y hy he => hg hx hy ((M.map 1).injective he)
    have hvProj (t : unitInterval) : π (v t.val) = g'.map t := by
      calc
        π (v t.val) = π (M.coverLift (1,u t.val)) := congrArg π (hMove t.val)
        _ = M.map 1 (π (u t.val)) := M.coverLift_projected 1 (u t.val)
        _ = g'.map t := congrArg (M.map 1) (huProj t)
    have hGood' : Good v := ⟨⟨g',hg',hvProj⟩,hvReg,hvSimple,hvJ,hvOrigin,hvOuter,hvShell,hvProtect,hvTrans⟩
    have hId : v = fun t => M.coverLift (1,u t) := funext hMove
    refine ⟨M,?_,?_,?_,?_⟩
    · exact hId ▸ hGood'
    · exact hId ▸ hvFin
    · exact hId ▸ hvDrop
    · intro t x hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact hFix i t x hi
  obtain ⟨M,w,hMove,hw,hwSmooth,hwDeck,hOne,hFixed⟩ :=
    exists_actual_fermi_cyclic_motion_with_one_crossing γ hγ s q hq hDeck A Good hGood hFin hStep
  obtain ⟨_,hwReg,hwSimple,hwJ,hwOrigin,hwOuter,hwShell,hwProtect,hwTrans⟩ := hw
  obtain ⟨t₀,ht₀,n,hOnly,hStart,hEnd,hStrip⟩ :=
    actual_fermi_original_open_strip_of_one_cyclic_contact (γ : SL(2, ℝ)) hγ s w hwSmooth hwDeck hOne
  exact ⟨M,w,t₀,n,hMove,hwDeck,hwSmooth,hwReg,hwSimple,
    fun i t x hx => hFixed t x (mem_iUnion.mpr ⟨i,hx⟩),hwJ,hwOrigin,hwOuter,hwShell,hwProtect,
    ht₀,hOnly,hStart,hEnd,hwTrans t₀ n hStart,hStrip⟩

end WP.Spectral.RelativeGeodesic
