import Papers.WP.Proof.Local.TwoRootSignedProduct.Product

/-! Uniform actual root functional control before ALL bounded topologies,
physical length vectors and bounded tests. This is a true consumer of the
existing native frame-window estimate, not an I_f/V result assumption. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.PairFunctional
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.ActualSignedFibre WP.V5.SignedWP WP.V5.RawFibre

/-- Common actual bound before every root topology/slice/physical vector.
Its finite cap and edge-box dependence is explicit and permits order zero. -/
theorem uniform_capped_signed_coordinate_bound (R : ℝ) (hR : 0≤R) (j B : ℕ)
    (W : ℝ) (hW : 0≤W) :
    ∃C : ℝ,0≤C ∧ ∀(P : PsiTheory)(G : WeilPeterssonGeometry.{u,v} P)
      (H : HyperbolicCurveGeometry.{u,v,w} G)(A : AmbientRealization H)(hc : CompleteAmbient A)
      (SB : SourceBundle A hc)(g b : ℕ)(st : WP.Stable g b)
      (S : ClassicalWPTypeSource SB g b st)(Slices : ClassicalBorderedTypeSource S),
      2*g+b≤B→∀(L : Fin b→ℝ)(hL : ∀i,0≤L i),(∀i,L i≤W)→
      ∀(f : BorelWindowTest R j)(K : ℝ),0≤K→(∀a,|f.val a|≤K)→
      ∀Y : G.Moduli g b L,
        |sameGSignedFibre S Slices L hL R j (extendWindowTest f.val) Y|≤C*K:=by
  obtain ⟨M,hM⟩:=uniform_sameG_window_bound R hR
  let C : ℝ:=(M:ℝ)^j*(2*Real.pi*(B:ℝ)+(B:ℝ)*W*Real.sinh (R/2))
  have hsinh : 0≤Real.sinh (R/2):=Real.sinh_nonneg_iff.mpr (by positivity)
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro P G H A hc SB g b st S Slices hCap L hL hLW f K hK hfK Y
  have hbound:=hM P G H A hc SB g b st S Slices L hL j f.val f.property.1 K hK hfK Y
  have hb : b≤B:=by omega
  have hbR : (b:ℝ)≤B:=by exact_mod_cast hb
  have hcapR : 2*(g:ℝ)+(b:ℝ)≤B:=by exact_mod_cast hCap
  have hsum : (∑i : Fin b,L i)≤(B:ℝ)*W:=by
    calc
      _≤∑_i : Fin b,W:=Finset.sum_le_sum (fun i _=>hLW i)
      _=(b:ℝ)*W:=by simp
      _≤(B:ℝ)*W:=mul_le_mul_of_nonneg_right hbR hW
  have hgeom : 2*Real.pi*(2*(g:ℝ)+(b:ℝ)-2)+(∑i : Fin b,L i)*Real.sinh (R/2)≤
      2*Real.pi*(B:ℝ)+(B:ℝ)*W*Real.sinh (R/2):=by
    exact add_le_add (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      (mul_le_mul_of_nonneg_right hsum hsinh)
  calc
    _≤(M:ℝ)^j*K*(2*Real.pi*(2*(g:ℝ)+(b:ℝ)-2)+(∑i : Fin b,L i)*Real.sinh (R/2)):=hbound
    _≤(M:ℝ)^j*K*(2*Real.pi*(B:ℝ)+(B:ℝ)*W*Real.sinh (R/2)):=
      mul_le_mul_of_nonneg_left hgeom (by positivity)
    _=C*K:=by dsimp [C];ring

/-- Actual root-WP integral control with the same constant before all root
choices. Integrability is proved, and zero volumes require no division. -/
theorem uniform_capped_signed_WP_integral_bound (R : ℝ) (hR : 0≤R) (j B : ℕ)
    (W : ℝ) (hW : 0≤W) :
    ∃C : ℝ,0≤C ∧ ∀(P : PsiTheory)(G : WeilPeterssonGeometry.{u,v} P)
      (H : HyperbolicCurveGeometry.{u,v,w} G)(A : AmbientRealization H)(hc : CompleteAmbient A)
      (SB : SourceBundle A hc)(g b : ℕ)(st : WP.Stable g b)
      (S : ClassicalWPTypeSource SB g b st)(Slices : ClassicalBorderedTypeSource S),
      2*g+b≤B→∀(L : Fin b→ℝ)(hL : ∀i,0≤L i),(∀i,L i≤W)→
      ∀(f : BorelWindowTest R j)(K : ℝ),0≤K→(∀a,|f.val a|≤K)→
        Integrable (sameGSignedFibre S Slices L hL R j (extendWindowTest f.val)) (G.wpMeasure g b L) ∧
        |∫Y,sameGSignedFibre S Slices L hL R j (extendWindowTest f.val) Y ∂G.wpMeasure g b L|≤
          C*K*(G.wpMeasure g b L univ).toReal:=by
  obtain ⟨C,hC,hBound⟩:=uniform_capped_signed_coordinate_bound R hR j B W hW
  refine ⟨C,hC,?_⟩
  intro P G H A hc SB g b st S Slices hCap L hL hLW f K hK hfK
  let : IsFiniteMeasure (G.wpMeasure g b L):=⟨lt_top_iff_ne_top.mpr (G.finite_volume g b L st hL)⟩
  refine ⟨integrable_sameGSignedFibre S Slices L hL R hR j f.val f.property.1 K hK hfK,?_⟩
  have he:=norm_integral_le_of_norm_le_const
    (μ:=G.wpMeasure g b L) (f:=sameGSignedFibre S Slices L hL R j (extendWindowTest f.val)) (C:=C*K)
    (Filter.Eventually.of_forall (fun Y=>by
      simpa only [Real.norm_eq_abs] using hBound P G H A hc SB g b st S Slices hCap L hL hLW f K hK hfK Y))
  simpa only [Real.norm_eq_abs,measureReal_def] using he

end WP.V5.Stage1.PairFunctional
