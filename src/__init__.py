def __getattr__(name: str):
    if name == "ConjecturerPipeline":
        from .application.pipeline import ConjecturerPipeline

        return ConjecturerPipeline
    if name == "MathlibFile":
        from .entity.mathlib import MathlibFile

        return MathlibFile
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")
