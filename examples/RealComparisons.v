Require Import Reals ZArith.
Require Coq.extraction.Extraction.
Open Scope R_scope.
Definition comparison_le_flag(x y:R):R:=if Rle_dec x y then 1 else 0.
Definition comparison_le_branch(x y:R):R:=if Rle_dec x y then x+2*y else x-y.
Definition comparison_lt_flag(x y:R):R:=if Rlt_dec x y then 1 else 0.
Definition comparison_eq_flag(x y:R):R:=if Req_EM_T x y then 1 else 0.
Definition comparison_integer_le(x y:Z):bool:=Z.leb x y.
Definition comparison_helper(x:R):R:=x*x+1.
Definition comparison_linked_le(x y:R):R:=if Rle_dec x y then comparison_helper x else comparison_helper y.
Definition comparison_linked_lt(x y:R):R:=if Rlt_dec x y then comparison_helper x else comparison_helper y.
Definition comparison_linked_eq(x y:R):R:=if Req_EM_T x y then comparison_helper x else comparison_helper y.
Definition comparison_le_alias:=Rle_dec.
Extraction Language JSON.
Extraction "real_comparisons.json" comparison_le_flag comparison_le_branch
 comparison_lt_flag comparison_eq_flag comparison_integer_le comparison_linked_le
 comparison_linked_lt comparison_linked_eq comparison_le_alias.
