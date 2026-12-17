import Base
import ./EBNF_EX.bend as EbnfEx
import ./GLL_EX.bend as GllEx
import ./RUN_EX.bend as RunEx
import ./EXACT_EX.bend as ExactEx
import ./ORACLE_EX.bend as OracleEx
import ./EXTENT_EX.bend as ExtentEx
import ./TABLES_EX.bend as TablesEx
import ./PREDICT_EX.bend as PredictEx
import ./SUPPORT_EX.bend as SupportEx
import ./LAZY_EX.bend as LazyEx
import ./REUSE_EX.bend as ReuseEx
import ./COVER_EX.bend as CoverEx
import ./NEED_EX.bend as NeedEx
import ./STEPCHECK_EX.bend as StepCheckEx

# THE EXAMPLES. `bend EXAMPLES.bend` checks each example of the core by computation: a false
# one makes it fail. They show the definitions on small grammars, and the translation and the
# parsers against expected steps, written out (README.md has every file).
