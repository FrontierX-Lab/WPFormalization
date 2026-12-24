import Papers.WP.Proof.RandomGeometry.V5BCNative.DecorationPath.Connectivity

/-! Removing the common lambda gauge from the ACTUAL side-centre formulas.
Even null/invalid angular arrays are handled, so Borel maps need no unstated
positive-cell extension or probability fallback. -/
noncomputable section
set_option maxHeartbeats 4000000
open MeasureTheory Set
namespace WP.V5.Brownian.BC.DecorationPath
open Common VertexRoot CyclicReroot
open WP.V5.Brownian.BC.Geometry

lemma sideCentre_logRatio_nonzero (L : LambdaTriple) (hL : ∀ j, L j≠0) (j : Fin 3) :
    sideCentre L j=Real.log (L (j+1))-Real.log (L (j+2)) := by
  have h0 := hL 0
  have h1 := hL 1
  have h2 := hL 2
  have hs : Real.sqrt 2≠0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  fin_cases j <;> simp [sideCentre,horocycleData,Real.log_div,Real.log_mul,h0,h1,h2,hs] <;> ring

lemma sideCentre_scale_any (c : ℝ) (hc : c≠0) (L : LambdaTriple) (h0 : L 0≠0) (j : Fin 3) :
    sideCentre (scaleTriple c L) j=sideCentre L j := by
  by_cases h1 : L 1=0
  · fin_cases j <;> simp [sideCentre,horocycleData,scaleTriple,h1]
  by_cases h2 : L 2=0
  · fin_cases j <;> simp [sideCentre,horocycleData,scaleTriple,h2]
  have hn (k : Fin 3) : L k≠0 := by fin_cases k <;> assumption
  have hnS : ∀ k : Fin 3, (scaleTriple c L) k≠0 := fun k => mul_ne_zero hc (hn k)
  rw [sideCentre_logRatio_nonzero (scaleTriple c L) hnS j,
    sideCentre_logRatio_nonzero L hn j]
  simp only [scaleTriple,Real.log_mul hc (hn _)]
  ring

def localCentre (ab : ℝ×ℝ) (j : Fin 3) : ℝ := sideCentre (headLambdas ab) j

def interiorCentre (p : PatchShape) (x : Coordinates p.shape) (i : InteriorIndex p) (j : Fin 3) : ℝ :=
  Sum.elim (fun c => localCentre (cubicAngles p.shape x c) j) (fun _ => 0) i

lemma actual_cubic_centre (t : FiniteTree) (c : CubicIndex t.1) (j : Fin 3) :
    vertexCentre (.inl t) (vertexIndexEquiv t (vertexPartitionEquiv t.1 (Sum.inl c))) j=
      localCentre (cubicAngles t.1 t.2 c) j := by
  let v := vertexIndexEquiv t (vertexPartitionEquiv t.1 (Sum.inl c))
  have hv := actual_vertexAngles_cubic t c
  have he : vertexLambdas (.inl t) v=
      scaleTriple (incomingLambda (.inl t) v) (headLambdas (cubicAngles t.1 t.2 c)) :=
    funext (actual_vertexLambdas_head (.inl t) v _ hv)
  change vertexCentre (.inl t) v j=_
  rw [vertexCentre,hv,he]
  exact sideCentre_scale_any _ (ne_of_gt (Real.exp_pos _)) _ (by simp [headLambdas]) j

lemma actual_interior_centre (p : PatchShape) (x : Coordinates p.shape) (i : InteriorIndex p) (j : Fin 3) :
    vertexCentre (.inl ⟨p.shape,x⟩) (interiorGeometricVertex p x i) j=interiorCentre p x i j := by
  cases i with
  | inl c => exact actual_cubic_centre ⟨p.shape,x⟩ c j
  | inr r =>
    change vertexCentre (.inl ⟨p.shape,x⟩)
      (vertexIndexEquiv ⟨p.shape,x⟩ (vertexPartitionEquiv p.shape (Sum.inr (redPieceLeaf p r)))) j=0
    have hv := actual_vertexAngles_leaf (⟨p.shape,x⟩ : FiniteTree) (redPieceLeaf p r)
    rw [vertexCentre,hv]

lemma measurable_localCentre (j : Fin 3) : Measurable (fun ab : ℝ×ℝ => localCentre ab j) := by
  fin_cases j <;> dsimp [localCentre,sideCentre,horocycleData,headLambdas] <;> fun_prop

lemma measurable_cubic_localCentre (s : Shape) (j : Fin 3) : ∀ c : CubicIndex s,
    Measurable (fun x : Coordinates s => localCentre (cubicAngles s x c) j) := by
  induction s with
  | nil => intro c; exact Empty.elim c
  | node u l r hl hr =>
    cases u
    intro c
    rcases c with _ | (c | c)
    · exact (measurable_localCentre j).comp (WP.V5.BC.measurable_firstAngles l r)
    · exact (hl c).comp (WP.V5.BC.measurable_leftCoordinates l r)
    · exact (hr c).comp (WP.V5.BC.measurable_rightCoordinates l r)

lemma measurable_interiorCentre (p : PatchShape) (i : InteriorIndex p) (j : Fin 3) :
    Measurable (fun x : Coordinates p.shape => interiorCentre p x i j) := by
  cases i with
  | inl c => exact measurable_cubic_localCentre p.shape j c
  | inr _ => exact measurable_const

end WP.V5.Brownian.BC.DecorationPath
